module
public import HeunSpectralTrees.LowContact.Reciprocal
public import HeunSpectralTrees.LowContact.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Phases of ratios and the two sides of a radial cut -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowContact
open Real

variable {z w : ℂ} {a b : ℝ}

theorem Phase.inv (h : Phase z a) : Phase z⁻¹ (-a) := by
  refine ⟨inv_ne_zero h.1,?_⟩
  have ht : turn (-a) = (turn a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← turn_add,neg_add_cancel,turn_zero]
  rw [ht,norm_inv,Complex.ofReal_inv,← mul_inv,h.2.symm]

theorem Phase.div (h : Phase z a) (h' : Phase w b) : Phase (z/w) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact phase_mul h h'.inv

theorem Phase.plus_two (h : Phase z a) : Phase z (a+2) := by
  rw [show a+2 = a+1+1 by ring]
  exact ⟨h.1,by rw [turn_add,turn_add,turn_one]; simpa using h.2⟩

theorem Phase.minus_two (h : Phase z a) : Phase z (a-2) := by
  refine ⟨h.1,?_⟩
  have ht : turn (a-2) = turn a := by
    rw [show a-2 = a+(-1)+(-1) by ring,turn_add,turn_add,turn_neg,turn_one]
    simp
  rw [ht]
  exact h.2

theorem Phase.arg_eq (h : Phase z a) (ha : -1 < a) (ha' : a ≤ 1) : z.arg = π*a := by
  calc
    _ = ((‖z‖:ℂ)*turn a).arg := congrArg Complex.arg h.2
    _ = _ := by rw [Complex.arg_real_mul _ (norm_pos_iff.mpr h.1),turn_arg ha ha']

theorem Phase.im_pos (h : Phase z a) (ha : 0 < a) (ha' : a < 1) : 0 < z.im := by
  simpa [turn_zero] using (h.sign (b := 0) (by linarith) (by linarith)).2.mpr ha

theorem Phase.im_neg (h : Phase z a) (ha : -1 < a) (ha' : a < 0) : z.im < 0 := by
  apply Complex.arg_neg_iff.mp
  rw [h.arg_eq ha (by linarith)]
  exact mul_neg_of_pos_of_neg pi_pos ha'

theorem Phase.re_nonpos (h : Phase z a) (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) : z.re ≤ 0 := by
  have hc : cos (π*a) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have he := h.rotate_re 0
  simp only [neg_zero,turn_zero,mul_one,sub_zero] at he
  exact he.trans_le (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hc)

theorem Phase.delta_pos (h : Phase z a) (ha : 0 < a) (ha' : a < 1) :
    0 < delta z ∧ delta z < 1-a := by
  have hz := h.im_pos ha ha'
  refine ⟨delta_end_pos hz,?_⟩
  simpa [h.arg_eq (by linarith) ha'.le, mul_div_cancel_left₀ _ pi_pos.ne'] using delta_bound hz

theorem Phase.delta_neg (h : Phase z a) (ha : -1 < a) (ha' : a < 0) :
    -(1+a) < delta z ∧ delta z < 0 := by
  have hz := h.im_neg ha ha'
  have hc : Phase (starRingEnd ℂ z) (-a) := by
    refine ⟨by simpa using h.1,?_⟩
    rw [RCLike.norm_conj,turn_neg]
    simpa using congrArg (starRingEnd ℂ) h.2
  have hu := (hc.delta_pos (by linarith) (by linarith)).2
  have hn : (1-z).arg ≠ π :=
    (Complex.arg_lt_pi_iff.mpr (.inr (show 0 < (1-z).im by simpa using hz).ne')).ne
  rw [delta_conj hn] at hu
  exact ⟨by linarith,delta_end_neg hz⟩

end HeunSpectralTrees.LowContact
