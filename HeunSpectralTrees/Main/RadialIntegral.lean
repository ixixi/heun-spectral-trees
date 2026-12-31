module

public import HeunSpectralTrees.Main.RadialBeta
public import HeunSpectralTrees.Main.ConvergentBranch
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # The primitive of the exterior moment expansion along a radial path -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric MeasureTheory Bornology Set

variable {k : ℕ} (A : Operator k)

def radialRemainder (t : ℂ) (x : ℝ) : ℂ :=
  ((1-x)^((k:ℝ)⁻¹) : ℝ) * (A.branchValue (x/t) - 1) / (x:ℂ)

def radialTerm (t : ℂ) (m : ℕ) (x : ℝ) : ℂ :=
  ((x^m*(1-x)^((k:ℝ)⁻¹)) : ℝ) * (PowerSeries.coeff (m+1) A.branchSeries / t^(m+1))

theorem radialTerm_integral (t : ℂ) (m : ℕ) :
    (∫ x in (0:ℝ)..1, A.radialTerm t m x) = A.moment (m+1) / t^(m+1) / ((m:ℂ)+1) := by
  simp only [radialTerm]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,← radialBeta,
    ← mul_div_assoc,radialBeta_moment,div_right_comm]

theorem radialTerm_bound (t : ℂ) (m : ℕ) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖A.radialTerm t m x‖ ≤ ‖PowerSeries.coeff (m+1) A.branchSeries / t^(m+1)‖ := by
  have hp := sub_nonneg.mpr hx.2
  have hr := Real.rpow_nonneg hp ((k:ℝ)⁻¹)
  rw [radialTerm,norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le m) hr)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left hr (pow_le_one₀ hx.1.le hx.2)).trans
      (Real.rpow_le_one hp (sub_le_self _ hx.1.le) (by positivity)))

theorem radialTerm_sum :
    ∀ᶠ t in cobounded ℂ,
      (Summable fun m : ℕ => ‖PowerSeries.coeff (m+1) A.branchSeries / t^(m+1)‖) ∧
        ∀ x ∈ Ioc (0:ℝ) 1, HasSum (fun m => A.radialTerm t m x) (A.radialRemainder t x) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp A.branch_series
  filter_upwards [(tendsto_inv₀_cobounded (α:=ℂ)).eventually (ball_mem_nhds (0:ℂ) hr)]
    with t ht
  constructor
  · have hh := ((hasSum_nat_add_iff' 1).mpr (h t⁻¹ ht)).summable
    simpa only [inv_pow,div_eq_mul_inv] using summable_norm_iff.mpr hh
  intro x hx
  have hxt : (x:ℂ)/t ∈ ball (0:ℂ) r := by
    rw [dist_zero_right] at ht
    rw [mem_ball,dist_zero_right]
    rw [div_eq_mul_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans_lt ht
  have hh := (hasSum_nat_add_iff' 1).mpr (h _ hxt)
  simp only [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    branchSeries_constant, pow_zero, mul_one] at hh
  refine ((hh.mul_left (((1-x)^((k:ℝ)⁻¹) : ℝ) : ℂ)).div_const (x:ℂ)).congr_fun fun m => ?_
  have hx0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  rw [radialTerm,Complex.ofReal_mul,Complex.ofReal_pow,div_pow,eq_div_iff hx0]
  ring

theorem radialRemainder_integral :
    ∀ᶠ t in cobounded ℂ, HasSum (fun m : ℕ => A.moment (m+1) / t^(m+1) / (m+1))
      (∫ x in (0:ℝ)..1, A.radialRemainder t x) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.pos
  filter_upwards [A.radialTerm_sum] with t ht
  simp_rw [← A.radialTerm_integral]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ => ‖PowerSeries.coeff (m+1) A.branchSeries / t^(m+1)‖)
    (fun m => ?_) (fun m => ?_) (Eventually.of_forall fun _ _ => ht.1)
    intervalIntegrable_const ?_
  · have hc : Continuous (A.radialTerm t m) :=
      (Complex.continuous_ofReal.comp (radialBeta_continuous (a:=(k:ℝ)⁻¹)
        (by positivity) m)).mul continuous_const
    exact hc.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun x => A.radialTerm_bound t m x
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall ht.2

end HeunSpectralTrees.Operator
