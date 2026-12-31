module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Principal arguments along a radial cut -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open scoped ComplexConjugate
open Real

def turn (x : ℝ) : ℂ := Complex.exp (((π*x:ℝ):ℂ)*Complex.I)
def delta (z : ℂ) : ℝ := -Complex.arg (1-z)/π
def δ (P z : ℂ) := delta (z/P)

theorem turn_ne (x : ℝ) : turn x ≠ 0 := Complex.exp_ne_zero _
theorem turn_zero : turn 0 = 1 := by simp [turn]
theorem turn_one : turn 1 = -1 := by simp [turn, Complex.exp_pi_mul_I]
theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp only [turn,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem turn_neg (x : ℝ) : turn (-x) = conj (turn x) := by
  simp [turn,← Complex.exp_conj]
theorem turn_arg {x : ℝ} (hx : -1 < x) (hx' : x ≤ 1) : (turn x).arg = π*x := by
  rw [turn,Complex.arg_exp_mul_I,toIocMod_eq_self]
  constructor <;> nlinarith [pi_pos]

theorem turn_im (x : ℝ) : (turn x).im = sin (π*x) := by
  exact Complex.exp_ofReal_mul_I_im _

theorem ne_im {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro he
  simp [he] at hz

theorem arg_compare {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (hz' : z.arg < π) (hl : -π < w.arg-z.arg) (hu : w.arg-z.arg ≤ π) :
    z.arg ≤ w.arg ↔ 0 ≤ (conj z*w).im := by
  rw [← Complex.arg_nonneg_iff, Complex.arg_mul (by simpa using hz) hw]
  · rw [Complex.arg_conj, ite_eq_right hz'.ne]; exact sub_nonneg.symm.trans (by rw [sub_eq_neg_add])
  · rw [Complex.arg_conj, ite_eq_right hz'.ne, ← sub_eq_neg_add]; exact ⟨hl,hu⟩

theorem delta_nonneg {z : ℂ} (h : 0 ≤ z.im) (h' : (1-z).arg ≠ π) :
    0 ≤ delta z := by
  apply div_nonneg _ pi_pos.le
  apply neg_nonneg.mpr
  rcases h.eq_or_lt with h|h
  · have him : (1-z).im = 0 := by simp [← h]
    have hre : 0 ≤ (1-z).re :=
      le_of_not_gt fun e => h' (Complex.arg_eq_pi_iff.mpr ⟨e,him⟩)
    exact (Complex.arg_eq_zero_iff.mpr ⟨hre,him⟩).le
  · exact (Complex.arg_neg_iff.mpr (by simpa using h)).le

theorem delta_end_pos {z : ℂ} (hz : 0 < z.im) : 0 < delta z := by
  exact div_pos (neg_pos.mpr (Complex.arg_neg_iff.mpr (by simpa using hz))) pi_pos

theorem delta_end_neg {z : ℂ} (hz : z.im < 0) : delta z < 0 := by
  have h : 0 < (1-z).im := by simpa using hz
  have ha := Complex.arg_nonneg_iff.mpr h.le
  have hp := lt_of_le_of_ne ha (fun e => h.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hp) pi_pos

theorem delta_conj {z : ℂ} (hz : (1-z).arg ≠ π) : delta (conj z) = -delta z := by
  have ht : 1-conj z = conj (1-z) := by simp
  rw [delta, ht, Complex.arg_conj, ite_eq_right hz, delta,neg_neg, neg_div, neg_neg]

theorem delta_inc {z : ℂ} (hz : 0 < z.im) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    delta (s*z) ≤ delta (t*z) := by
  rcases hs.eq_or_lt with e|hs
  · subst s
    rcases hst.eq_or_lt with e|ht
    · exact e ▸ le_rfl
    simpa [delta] using (delta_end_pos (z := t*z)
      (by simpa using mul_pos ht hz)).le
  have ht := hs.trans_le hst
  have hx : (1-s*z).im < 0 := by simpa using mul_pos hs hz
  have hy : (1-t*z).im < 0 := by simpa using mul_pos ht hz
  have hax := Complex.arg_neg_iff.mpr hx
  have hay := Complex.arg_neg_iff.mpr hy
  have hnx : 1-s*z ≠ 0 := fun e => hx.ne (by rw [e]; rfl)
  have hny : 1-t*z ≠ 0 := fun e => hy.ne (by rw [e]; rfl)
  refine div_le_div_of_nonneg_right (neg_le_neg
    ((arg_compare hny hnx (hay.trans pi_pos)
      (by linarith [Complex.neg_pi_lt_arg (1-s*z)])
      (by linarith [Complex.neg_pi_lt_arg (1-t*z)])).mpr ?_)) pi_pos.le
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_im,Complex.sub_re,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hst) hz.le]

theorem delta_zero : delta 0 = 0 := by simp [delta]

theorem delta_dec {z : ℂ} (hz : z.im < 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    delta (t*z) ≤ delta (s*z) := by
  have hc : ∀ r : ℝ, 0 ≤ r → delta (r*conj z) = -delta (r*z) := by
    intro r hr
    rw [show (r:ℂ)*conj z = conj (r*z) by simp]
    refine delta_conj ?_
    rcases hr.eq_or_lt with h|h
    · subst r
      simp [pi_pos.ne]
    have hp : 0 < (1-r*z).im := by simpa using mul_neg_of_pos_of_neg h hz
    exact (Complex.arg_lt_pi_iff.mpr (.inr hp.ne')).ne
  have hm := delta_inc (z := conj z) (by simpa using hz) hs hst
  rwa [hc s hs,hc t (hs.trans hst), neg_le_neg_iff] at hm

theorem delta_opp {z : ℂ} (hz : z.im = 0) (h : z.re ≤ 0) :
    delta z = 0 := by
  have hn := Complex.arg_eq_zero_iff.mpr
    (show 0 ≤ (1-z).re ∧ (1-z).im = 0 by simp [hz]; linarith)
  simp [delta,hn]

theorem delta_on_real (x : ℝ) :
    delta x = if 1 < x then -1 else 0 := by
  rw [delta,← Complex.ofReal_one,← Complex.ofReal_sub]
  split
  next h =>
    rw [Complex.arg_ofReal_of_neg (by linarith),neg_div, div_self pi_pos.ne']
  next h => rw [Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr (le_of_not_gt h)), neg_zero, zero_div]

end HeunSpectralTrees.LowContact
