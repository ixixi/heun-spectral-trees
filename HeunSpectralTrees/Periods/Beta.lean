module

public import HeunSpectralTrees.Periods.Deform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The beta weight in the radial projection

The change of variables u = 1 - x^k is made before evaluating the
integral. All derivative identities are on the open interval.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ}

theorem beta_jacobian (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    ((k : ℝ) * x^(k-1)) * ((k : ℝ)⁻¹ * (x^k) ^ ((k : ℝ)⁻¹ - 1)) = 1 := by
  have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hp : x^(k-1) * x = x^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [Real.rpow_sub_one (pow_ne_zero _ hx.ne'), Real.pow_rpow_inv_natCast hx.le hk.ne']
  field_simp
  exact hp

theorem beta_interval (hk : 0 < k) (F : ℝ → ℂ) :
    (∫ x in (0 : ℝ)..1, F (1-x^k)) =
      ∫ u in (0 : ℝ)..1, ((k : ℝ)⁻¹ * (1-u) ^ ((k : ℝ)⁻¹ - 1)) • F u := by
  let g := fun u : ℝ => ((k : ℝ)⁻¹ * u ^ ((k : ℝ)⁻¹ - 1)) • F (1-u)
  let f := fun x : ℝ => x ^ k
  let d := fun x : ℝ => (k : ℝ) * x ^ (k-1)
  have hf : ContinuousOn f (uIcc 0 1) := (continuous_id.pow k).continuousOn
  have hd (x : ℝ) (_ : x ∈ Ioo (min 0 1) (max 0 1)) : HasDerivAt f (d x) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).fun_pow k
  have hn (x : ℝ) (hx : x ∈ Ioo (min 0 1) (max 0 1)) : 0 ≤ d x := by
    rw [min_eq_left zero_le_one] at hx
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _)
  calc
    _ = ∫ x in (0 : ℝ)..1, d x • (g ∘ f) x := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp only [g, f, d, Function.comp_apply, smul_smul, beta_jacobian hk hx.1, one_smul]
    _ = ∫ u in f 0..f 1, g u :=
      intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hf hd hn
    _ = _ := by
      have h := intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_self, sub_zero] at h
      simp only [f, zero_pow hk.ne', one_pow, ← h, g, sub_sub_cancel]

theorem exterior_beta_formula (A : Operator k) (hk : 0 < k) :
    ∀ᶠ t in cobounded ℂ, HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
      ((k : ℂ)⁻¹ / t * ∫ u in (0 : ℝ)..1,
        ((1-u) ^ ((k : ℝ)⁻¹ - 1) : ℝ) • (rootFactor k (A.Q k) (u/t))⁻¹) := by
  filter_upwards [exterior_radial_formula A hk] with t ht
  have h := beta_interval hk (fun u : ℝ => (t * rootFactor k (A.Q k) (u/t))⁻¹)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] at h
  unfold radialDensity at ht
  rw [h] at ht
  rw [← intervalIntegral.integral_const_mul]
  convert ht using 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_inv, div_eq_mul_inv]
  ring

end HeunSpectralTrees.Periods
