module

public import HeunSpectralTrees.Main.Product
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring

/-! # Convergence of the normalized reciprocal fractional power -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology

variable {k : ℕ} (A : Operator k)

theorem branch_mul {f g : PowerSeries ℂ} {u v z : ℂ}
    (hf : HasSum (fun n => PowerSeries.coeff n f * z^n) u)
    (hg : HasSum (fun n => PowerSeries.coeff n g * z^n) v) :
    HasSum (fun n => PowerSeries.coeff n (f*g) * z^n) (u*v) := by
  have h₁ := summable_norm_iff.mpr hf.summable
  have h₂ := summable_norm_iff.mpr hg.summable
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂
  rw [hf.tsum_eq,hg.tsum_eq] at h
  rw [h]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂).of_norm.hasSum.congr_fun
    fun n => ?_
  rw [PowerSeries.coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp,pow_add]
  ring

theorem rootFactor_series (k : ℕ) (ξ : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => PowerSeries.coeff n (rootFactor k ξ) * z^n)
      ((1-z*ξ)^(-(k:ℂ)⁻¹)) := by
  have h := hasFPowerSeriesAt_iff.mp (Complex.one_add_cpow_hasFPowerSeriesAt_zero
    (a := -(k:ℂ)⁻¹))
  have ht : Tendsto (fun z : ℂ => -ξ*z) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun z : ℂ => -ξ*z) := by fun_prop
    simpa only [mul_zero] using hh.tendsto 0
  filter_upwards [ht.eventually h] with z hz
  simp only [zero_add, binomialSeries,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hz
  change HasSum (fun n => (-ξ*z)^n * Ring.choose (-(k:ℂ)⁻¹) n)
    ((1+ -ξ*z)^(-(k:ℂ)⁻¹)) at hz
  rw [show 1-z*ξ = 1+ -ξ*z by ring]
  refine hz.congr_fun fun n => ?_
  rw [rootFactor,← PowerSeries.smul_eq_C_mul,← PowerSeries.rescale_eq_subst,
    PowerSeries.coeff_rescale,PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one,mul_pow]
  ring

theorem product_series (k : ℕ) (s : Multiset ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum
      (fun n => PowerSeries.coeff n (s.map (rootFactor k)).prod * z^n)
      (s.map (fun ξ => (1-z*ξ)^(-(k:ℂ)⁻¹))).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine Eventually.of_forall fun z => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun fun n => ?_
    by_cases h : n = 0 <;> simp [PowerSeries.coeff_one,h]
  | cons ξ s ih =>
    filter_upwards [rootFactor_series k ξ,ih] with z hz hs
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact branch_mul hz hs

def branchValue (z : ℂ) :=
  ((A.Q k).roots.map (fun ξ => (1-z*ξ)^(-(k:ℂ)⁻¹))).prod

theorem branch_series :
    ∀ᶠ z in 𝓝 (0:ℂ), HasSum
      (fun n => PowerSeries.coeff n A.branchSeries * z^n) (A.branchValue z) := by
  rw [branchSeries_product]
  exact product_series k (A.Q k).roots

end HeunSpectralTrees.Operator
