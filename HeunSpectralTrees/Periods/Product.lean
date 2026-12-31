module

public import HeunSpectralTrees.Periods.Beta
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Radial beta integral with one factor per leading root

Multiplicity is built into the multiset. The local inverse of the k-th
power at one selects the same branch as the product normalized at zero.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]}

def radialProduct (k : ℕ) (s : Multiset ℂ) (z : ℂ) :=
  (s.map (fun ξ => (1 - z*ξ) ^ (k : ℂ)⁻¹)).prod

theorem radialProduct_pow (hk : 0 < k) (s : Multiset ℂ) (z : ℂ) :
    radialProduct k s z ^ k = (s.map (fun ξ => X - C ξ)).prod.reverse.eval z := by
  induction s using Multiset.induction_on with
  | empty => simp [radialProduct, reverse, reflect_one]
  | cons ξ s ih =>
    have hr : (X - C ξ).reverse.eval z = 1 - z*ξ := by
      rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, eval_mul, hr, ← ih]
    simp only [radialProduct, Multiset.map_cons, Multiset.prod_cons, mul_pow,
      Complex.cpow_nat_inv_pow _ hk.ne']

theorem radialProduct_near (k : ℕ) (s : Multiset ℂ) :
    Tendsto (fun z => radialProduct k s z) (𝓝 0) (𝓝 1) := by
  induction s using Multiset.induction_on with
  | empty => simpa only [radialProduct, Multiset.map_zero, Multiset.prod_zero] using
      (tendsto_const_nhds (x := (1 : ℂ)) (f := 𝓝 (0 : ℂ)))
  | cons ξ s ih =>
    have ha : AnalyticAt ℂ (fun z : ℂ => (1 - z*ξ) ^ (k : ℂ)⁻¹) 0 :=
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).cpow analyticAt_const (by simp)
    have hl := ha.continuousAt.tendsto.mul ih
    simpa only [radialProduct, Multiset.map_cons, Multiset.prod_cons, zero_mul, sub_zero,
      Complex.one_cpow, one_mul] using hl

theorem rootFactor_product (hk : 0 < k) (hQ : Q.Monic) :
    ∀ᶠ z in 𝓝 0, rootFactor k Q z = radialProduct k Q.roots z := by
  have hd : HasStrictDerivAt (fun x : ℂ => x^k) (k : ℂ) 1 := by
    simpa only [one_pow, mul_one] using hasStrictDerivAt_pow k (1 : ℂ)
  have hi := hd.eventually_left_inverse (Nat.cast_ne_zero.mpr hk.ne')
  have hh := (rootFactor_analytic k (show Q.reverse.eval 0 ∈ Complex.slitPlane by
    rw [eval_zero_reverse hQ]; exact Complex.one_mem_slitPlane)).continuousAt.tendsto
  rw [show rootFactor k Q 0 = 1 by simp [rootFactor, eval_zero_reverse hQ]] at hh
  filter_upwards [hh.eventually hi, (radialProduct_near k Q.roots).eventually hi] with z hf hg
  rw [← hf, ← hg, rootFactor_pow hk, radialProduct_pow hk,
    ← (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ]

theorem radialProduct_inv (k : ℕ) (s : Multiset ℂ) (z : ℂ) :
    (radialProduct k s z)⁻¹ = (s.map (fun ξ => (1-z*ξ) ^ (-(k : ℂ)⁻¹))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [radialProduct]
  | cons ξ s ih =>
    simp only [radialProduct, Multiset.map_cons, Multiset.prod_cons, mul_inv,
      Complex.cpow_neg] at ih ⊢
    rw [ih]

theorem exterior_product_formula (A : Operator k) :
    ∀ᶠ t in cobounded ℂ, HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
      ((k : ℂ)⁻¹ / t * ∫ u in (0 : ℝ)..1, ((1-u) ^ ((k : ℝ)⁻¹ - 1) : ℝ) •
        ((A.Q k).roots.map (fun ξ => (1 - u*ξ/t) ^ (-(k : ℂ)⁻¹))).prod) := by
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp (rootFactor_product A.pos A.monic)
  filter_upwards [exterior_beta_formula A A.pos, eventually_cobounded_le_norm (2/R),
    eventually_ne_cobounded 0] with t ht hn h₀
  convert ht using 2
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  have h : dist ((u : ℂ)/t) 0 < R := by
    rw [dist_zero_right, norm_div, div_lt_iff₀ (norm_pos_iff.mpr h₀), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu.1]
    linarith [(div_le_iff₀ hR).mp hn, hu.2]
  dsimp only
  rw [hr h, radialProduct_inv]
  simp only [div_mul_eq_mul_div]

end HeunSpectralTrees.Periods
