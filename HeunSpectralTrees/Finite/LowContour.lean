module

public import HeunSpectralTrees.Finite.LowRays

@[expose] public section

/-! Recover both initial interval weights from the contour relation. -/

namespace HeunSpectralTrees.Finite.Low

open Finset Real

noncomputable section

def contour (k : ℕ) (w : ℕ → ℝ) (a b : ℝ) : ℂ :=
  (a : ℂ) + (∑ j ∈ range k, phase k ((j : ℤ)+1) * w j) + phase k ((k : ℤ)+1) * b

private theorem im_weighted_phase (k : ℕ) (t : ℤ) (x : ℝ) :
    (phase k t * x).im = Real.sin (t * angle k) * x := by
  simp only [phase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add, Complex.exp_ofReal_mul_I_im]

theorem project_contour {k : ℕ} (hk : k = 3 ∨ k = 4) (w : ℕ → ℝ) (a b : ℝ)
    (hc : contour k w a b = 0) :
    weight k w 0 = a ∧ weight k w (k+1) = b := by
  have hs := (sin_pos hk).ne'
  unfold contour at hc
  rw [phase_opposite (by omega)] at hc
  constructor
  · have h := congrArg (fun z : ℂ => (phase k (-1) * z).im) hc
    simp only [mul_add, Finset.mul_sum, ← mul_assoc, ← phase_add, mul_neg, mul_zero,
      Complex.add_im, Complex.im_sum, Complex.neg_im, Complex.zero_im,
      show (-1 : ℤ)+1 = 0 by decide, phase_zero, neg_mul, one_mul, Complex.ofReal_im,
      im_weighted_phase] at h
    simp only [show ∀ j : ℕ, (-1 : ℤ)+(↑j+1) = j from fun j => by omega,
      Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.sin_neg, Int.cast_natCast] at h
    simp only [weight, ite_true, sineRatio, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    apply (div_eq_iff hs).mpr
    linarith
  · have h := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_sum, neg_mul, Complex.neg_im,
      im_weighted_phase, Complex.zero_im, Int.cast_add, Int.cast_natCast, Int.cast_one,
      one_mul] at h
    simp only [weight, Nat.succ_ne_zero, ite_false, ite_true, sineRatio, div_mul_eq_mul_div,
      Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    apply (div_eq_iff hs).mpr
    linarith

end
end HeunSpectralTrees.Finite.Low
