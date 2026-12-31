module

public import HeunSpectralTrees.Periods.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the contour series

The ratio bound is a single geometric majorant. On the band the same
bound will apply at every parameter, including the last one.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric
open scoped Topology Real

theorem contour_series {r : ℝ} (hr : 0 < r) (p : ℂ[X]) {t : ℂ} (ht : t ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z / (t*z)‖ ≤ 1 / 2) :
    HasSum (fun m : ℕ => (∮ z in C(0, r), (p.eval z / (t*z)) ^ m * (t*z)⁻¹))
      (∮ z in C(0, r), (t*z - p.eval z)⁻¹) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ => r * ((1 / 2 : ℝ) ^ m * (‖t‖ * r)⁻¹)) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap]
    have hp : Continuous (fun z => p.eval z) := continuous_iff_continuousAt.mpr fun z => (p.hasDerivAt z).continuousAt
    apply Measurable.aestronglyMeasurable
    fun_prop
  · refine Eventually.of_forall fun θ _ => ?_
    have hz : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
    rw [norm_smul, deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_mul, norm_pow,
      norm_inv, norm_mul, hz]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hb _ hz) m) (by positivity)) hr.le
  · exact Eventually.of_forall fun _ _ => ((summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right _).mul_left _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    have hz : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr]
    have hm := (hb _ hz).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)
    have hn : t * circleMap 0 r θ ≠ 0 :=
      mul_ne_zero ht (norm_ne_zero_iff.mp (ne_of_eq_of_ne hz hr.ne'))
    convert (hasSum_geometric_of_norm_lt_one hm).mul_right
      (t * circleMap 0 r θ)⁻¹ using 1
    rw [← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hn]

theorem contour_sum_coefficients {r : ℝ} (hr : 0 < r) (p : ℂ[X]) {t : ℂ} (ht : t ≠ 0)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z / (t*z)‖ ≤ 1 / 2) :
    HasSum (fun m : ℕ => (p ^ m).coeff m / t ^ (m+1))
      ((2 * π * Complex.I : ℂ)⁻¹ * (∮ z in C(0, r), (t*z - p.eval z)⁻¹)) := by
  have hh := (contour_series hr p ht hb).mul_left (2 * π * Complex.I : ℂ)⁻¹
  simpa only [contour_summand hr, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero] using hh

end HeunSpectralTrees.Periods
