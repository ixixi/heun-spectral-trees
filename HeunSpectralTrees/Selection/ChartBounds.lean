module

public import HeunSpectralTrees.Selection.ChartSmooth
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convex bounds for the mollified slope field
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory ContinuousLinearMap Complex
open scoped Convolution

namespace HeunSpectralTrees.Selection

variable {F : ℂ → ℂ} {U : Set ℂ} {x v a : ℂ} {R : ℝ}

theorem smoothField_bounds (n : ℕ) (hF : LocallyIntegrable F volume)
    (hh : ∀ᵐ z ∂volume, z ∈ U → ‖F z‖ ≤ R ∧ (v*(F z-a)).re ≤ 0)
    (hx : closedBall x (smallBump n).rOut ⊆ U) :
    ‖smoothField F n x‖ ≤ R ∧ (v*(smoothField F n x-a)).re ≤ 0 := by
  let p := (smallBump n).normed volume
  let q := fun z ↦ p (x-z)
  have hq : Continuous q := ((smallBump n).continuous_normed).comp (continuous_const.sub continuous_id')
  have hq' (z : ℂ) : 0 ≤ q z := (smallBump n).nonneg_normed _
  have hs : Function.support q ⊆ closedBall x (smallBump n).rOut := by
    intro z hz
    have hpz := (smallBump n).support_normed_eq.subset (show x-z ∈ Function.support p from hz)
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm] at hpz
    exact mem_closedBall.mpr hpz.le
  have hqc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hi := hF.integrable_smul_left_of_hasCompactSupport hq hqc
  have hqi := hq.integrable_of_hasCompactSupport hqc (μ := volume)
  have hq1 : (∫ z, q z) = 1 := by
    rw [show q = fun z ↦ p (x-z) from rfl,integral_sub_left_eq_self]
    exact (smallBump n).integral_normed
  rw [smoothField,convolution_lsmul_swap]
  constructor
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ z, q z * R := by
        refine integral_mono_ae hi.norm (hqi.mul_const _) ?_
        filter_upwards [hh] with z hz
        change ‖q z • F z‖ ≤ q z * R
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq' z)]
        by_cases h : q z = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (hz (hx (hs h))).1 (hq' z)
      _ = R := by rw [integral_mul_const,hq1,one_mul]
  · rw [mul_sub,sub_re,sub_nonpos,← integral_const_mul]
    have he := integral_re (hi.const_mul v)
    simp only [RCLike.re_to_complex] at he
    change (∫ z, v * (q z • F z)).re ≤ (v*a).re
    rw [← he]
    calc
      _ ≤ ∫ z, q z * (v*a).re := by
        refine integral_mono_ae (hi.const_mul v).re (hqi.mul_const _) ?_
        filter_upwards [hh] with z hz
        by_cases h : q z = 0
        · simp [h]
        have hl := (hz (hx (hs h))).2
        rw [mul_sub,sub_re,sub_nonpos] at hl
        rw [mul_smul_comm,smul_re,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hl (hq' z)
      _ = _ := by rw [integral_mul_const,hq1,one_mul]

end HeunSpectralTrees.Selection
