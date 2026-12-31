module

public import HeunSpectralTrees.Main.Inversion
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The product formula for the moments, including repeated and zero roots -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k : ℕ} (A : Operator k)

/-- Expansion of a single normalized factor at the origin. -/
def rootFactor (k : ℕ) (ξ : ℂ) : PowerSeries ℂ :=
  PowerSeries.subst (PowerSeries.C (-ξ) * PowerSeries.X)
    (PowerSeries.binomialSeries ℂ (-(k:ℂ)⁻¹))

theorem rootFactor_constant (ξ : ℂ) :
    PowerSeries.constantCoeff (rootFactor k ξ) = 1 := by
  have h : PowerSeries.constantCoeff (PowerSeries.C (-ξ) * PowerSeries.X) = 0 := by simp
  exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero h
    (PowerSeries.binomialSeries ℂ (-(k:ℂ)⁻¹))).trans (by simp)

theorem rootFactor_power (hk : 0 < k) (ξ : ℂ) :
    rootFactor k ξ ^ k * (↑(X-C ξ).reverse : PowerSeries ℂ) = 1 := by
  have e : (↑((X-C ξ).reverse - 1 : ℂ[X]) : PowerSeries ℂ) =
      PowerSeries.C (-ξ) * PowerSeries.X := by
    rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one,
      sub_right_comm, sub_self, zero_sub, ← neg_mul, ← map_neg, coe_mul, coe_C, coe_X]
  have h := normalized_root (P := (X-C ξ).reverse) hk (by rw [e]; simp)
  rw [e] at h
  exact h

theorem roots_power (hk : 0 < k) (s : Multiset ℂ) :
    (s.map (rootFactor k)).prod ^ k *
      (↑(s.map (fun ξ => X-C ξ)).prod.reverse : PowerSeries ℂ) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [reverse, reflect_one]
  | cons ξ s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      mul_pow, reverse_mul_of_domain, coe_mul, mul_mul_mul_comm, rootFactor_power hk, ih, one_mul]

theorem normalized_root_unique {f g q : PowerSeries ℂ} (hk : 0 < k)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (hfp : f^k*q = 1) (hgp : g^k*q = 1) : f = g := by
  have hq : q ≠ 0 := by intro h; simp [h] at hfp
  have h : f^k - g^k = 0 := sub_eq_zero.mpr (mul_right_cancel₀ hq (hfp.trans hgp.symm))
  rw [← (Commute.all f g).mul_geom_sum₂ k] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp h).resolve_right
  intro e
  have z := congrArg PowerSeries.constantCoeff e
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact hn (by simpa [map_sum, hf, hg] using z)

theorem branchSeries_product :
    A.branchSeries = ((A.Q k).roots.map (rootFactor k)).prod := by
  apply normalized_root_unique A.pos A.branchSeries_constant _ A.branchSeries_power
  · have h := roots_power A.pos (A.Q k).roots
    rw [← (IsAlgClosed.splits (A.Q k)).eq_prod_roots_of_monic A.monic] at h
    exact h
  · simp [map_multiset_prod, Multiset.map_map, rootFactor_constant]

theorem moment_product (m : ℕ) :
    A.moment m = (m.factorial:ℂ) / (ascPochhammer ℂ m).eval (1+(k:ℂ)⁻¹) *
      PowerSeries.coeff m ((A.Q k).roots.map (rootFactor k)).prod := by
  rw [moment_formula, branchSeries_product]

end HeunSpectralTrees.Operator
