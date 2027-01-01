module

public import HeunSpectralTrees.LowContact.BranchPowers
public import HeunSpectralTrees.Finite.LowRays

@[expose] public section

/-! # The two determinations beyond a collinear pole -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {t x a : ℝ}

theorem sheet_angle (hx : 0 < x) (hs : LowRadial.side Q i j t =
    Complex.exp ((a:ℂ)*Complex.I)*(x:ℂ))
    (ha : |a - LowRadial.tilt Q i j| ≤ π/2) :
    sheet Q i j t =
      Complex.exp (((a:ℂ)*Complex.I)*(-((k:ℂ)⁻¹))) * (x:ℂ)^(-((k:ℂ)⁻¹)) := by
  let b := LowRadial.tilt Q i j
  have hw : turned Q i j t =
      Complex.exp ((((a-b:ℝ):ℂ)*Complex.I) + Real.log x) := by
    rw [turned,hs,← mul_assoc,← Complex.exp_add,Complex.exp_add
      ((((a-b:ℝ):ℂ)*Complex.I)) (↑(Real.log x)),← Complex.ofReal_exp,Real.exp_log hx]
    congr 2
    rw [Complex.ofReal_sub];unfold b;ring
  have he : Complex.log (turned Q i j t)=(((a-b:ℝ):ℂ)*Complex.I) + Real.log x := by
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    rw [hw,Complex.log_exp]
    · simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,b]
      linarith [pi_pos]
    simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,b]
    linarith [pi_pos]
  have hn : turned Q i j t ≠ 0 := hw ▸ Complex.exp_ne_zero _
  rw [sheet,Complex.cpow_def_of_ne_zero hn,he,Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr hx.ne'),← Complex.ofReal_log hx.le,← Complex.exp_add,← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_sub]
  unfold b;ring

theorem sheet_pos (hQ : Good Q) (hx : 0 < x) (hs : LowRadial.side Q i j t = (x:ℂ)) :
    sheet Q i j t = (x:ℂ)^(-((k:ℂ)⁻¹)) := by
  simpa using sheet_angle (Q := Q) (i := i) (j := j) (t := t) (a := 0)
    hx (by simpa using hs) (by simpa using tilt_bound hQ i j)

theorem sheet_neg (hx : 0 < x) (hs : LowRadial.side Q i j t = -(x:ℂ))
    (ha : a = π ∨ a = -π) (ht : LowRadial.tilt Q i j = a/2) :
    sheet Q i j t =
      Complex.exp (((a:ℂ)*Complex.I)*(-((k:ℂ)⁻¹))) * (x:ℂ)^(-((k:ℂ)⁻¹)) := by
  apply sheet_angle hx
  · rw [hs]
    rcases ha with rfl|rfl
    · rw [Complex.exp_pi_mul_I,neg_one_mul]
    rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,neg_one_mul]
  rw [ht,abs_le]
  rcases ha with rfl|rfl <;> constructor <;> linarith [pi_pos]

theorem change_bank {P : Fin (k+1) → ℂ} {l m : Fin (k+1)} {r : ℝ}
    (hx : 0 < x) (hs : LowRadial.side Q i j t = -(x:ℂ))
    (hs' : LowRadial.side P l m r = -(x:ℂ)) (ht : LowRadial.tilt Q i j = -π/2)
    (ht' : LowRadial.tilt P l m = π/2) :
    sheet Q i j t = phase k 2 * sheet P l m r := by
  rw [sheet_neg hx hs (Or.inr rfl) ht,sheet_neg hx hs' (Or.inl rfl) ht',
    ← mul_assoc,phase,angle,← Complex.exp_add]
  congr 2
  push_cast
  ring

end Broken
end HeunSpectralTrees.LowContact.Motion
