module

public import HeunSpectralTrees.Finite.BoxPoint
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # The exponential tangent and rational enclosures of the loss multiplier -/

namespace HeunSpectralTrees.Finite.High

noncomputable section

def lambda₀ := Real.exp (-(76:ℝ)/100)
def a₀ := B*C^2*lambda₀

def expPartial (degree : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (degree+1), (-(76:ℝ)/100)^m / m.factorial

set_option maxHeartbeats 2000000 in
theorem lambda_bounds : (46766:ℝ)/100000 < expPartial 15 ∧
    expPartial 15 ≤ lambda₀ ∧ lambda₀ ≤ expPartial 16 := by
  have h := Real.exp_bound (x := -(76:ℝ)/100) (by norm_num) (n := 18) (by decide)
  rw [abs_le] at h
  unfold lambda₀ expPartial
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem aLo_lt : aLo < a₀ := by
  unfold aLo a₀
  exact mul_lt_mul_of_pos_left (lambda_bounds.1.trans_le lambda_bounds.2.1)
    (by unfold B C; norm_num)

theorem log_tangent (u : ℝ) :
    (1-Real.exp (-2*u))/2 ≤ 1/2-88/100*lambda₀+lambda₀*u := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*u+76/100))
    (Real.exp_pos (-(76:ℝ)/100)).le
  rw [← Real.exp_add,show -(76:ℝ)/100+(-2*u+76/100) = -2*u by ring] at h
  unfold lambda₀
  linarith

theorem log_tangent_scaled {Z₂ I : ℝ}
    (h : Z₂ ≤ (1-Real.exp (-2*(C^2*I)))/2) :
    B*Z₂ ≤ B*(1/2-88/100*lambda₀)+a₀*I := by
  have h1 := mul_le_mul_of_nonneg_left (h.trans (log_tangent (C^2*I)))
    (show 0 ≤ B by unfold B; norm_num)
  unfold a₀
  linarith only [h1]

end
end HeunSpectralTrees.Finite.High
