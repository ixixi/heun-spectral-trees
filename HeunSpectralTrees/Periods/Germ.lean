module

public import HeunSpectralTrees.Periods.Indicial
public import HeunSpectralTrees.Periods.Laurent
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the meromorphic class

A homogeneous solution meromorphic at infinity vanishes there as a germ.
We work in the coordinate x = 1/t and prove the indicial obstruction for
the actual differential operator, including every lower coefficient of Q.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Finset
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {g : ℂ → ℂ}

/-- Normalizing by the order of a putative solution extracts the actual
indicial polynomial at infinity. -/
theorem pf_leading_limit (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    {a : ℂ → ℂ} {m : ℤ} (ha : AnalyticAt ℂ a 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x⁻¹ = x ^ m * a x) :
    Tendsto (fun x => x * pfOperator k Q g x⁻¹ / x ^ m)
      (𝓝[≠] (0 : ℂ)) (𝓝 (indicial k m * a 0)) := by
  unfold pfOperator indicial vandermondeSum
  rw [← sum_range_reflect (fun r => (k.choose r : ℂ) *
    ((-1 : ℂ) ^ r * rising m r / rising (alpha k) r)) (k + 1)]
  simp only [Nat.add_sub_cancel, Finset.mul_sum,
    div_eq_mul_inv (∑ i ∈ _, _), Finset.sum_mul]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  obtain ⟨b, hb, hb0, hjb⟩ := reciprocal_jet ha he (k - j)
  let P := derivative^[j] Q
  let c := ((k : ℂ) + 1 - j) / ((j.factorial : ℂ) * rising (alpha k) (k - j))
  have hl : Tendsto (fun x => c * P.reverse.eval x * b x) (𝓝[≠] (0 : ℂ))
      (𝓝 (c * P.reverse.eval 0 * b 0)) :=
    ((tendsto_const_nhds.mul (P.reverse.hasDerivAt 0).continuousAt).mul
      hb.continuousAt).mono_left nhdsWithin_le_nhds
  rw [show c * P.reverse.eval 0 = _ from leading_pf_coefficient hQ hm hjk, hb0] at hl
  convert hl.congr' _ using 2
  · ring
  filter_upwards [hjb, eventually_mem_nhdsWithin] with x hb' hx
  change x ≠ 0 at hx
  have hxm := zpow_ne_zero m hx
  have hxkj := pow_ne_zero (k - j) hx
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have hp := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ P
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id,
    show P.natDegree = k - j + 1 by dsimp [P]; rw [degree_derivative_iterate, hQ]; omega] at hp
  dsimp [P, c] at hp ⊢
  rw [← hp, hb', zpow_add₀ hx, zpow_natCast, inv_pow, pow_succ]
  field_simp

/-- No nonzero meromorphic germ solves the homogeneous equation. -/
theorem meromorphic_homogeneous (hk : 2 ≤ k)
    (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    (hg : MeromorphicAt (fun x : ℂ => g x⁻¹) 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), pfOperator k Q g x⁻¹ = 0) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x⁻¹ = 0 := by
  by_contra hn
  have ht : meromorphicOrderAt (fun x : ℂ => g x⁻¹) 0 ≠ ⊤ :=
    mt meromorphicOrderAt_eq_top_iff.mp hn
  obtain ⟨a, ha, ha0, he'⟩ := (meromorphicOrderAt_ne_top_iff hg).mp ht
  simp only [sub_zero, smul_eq_mul] at he'
  have hl := pf_leading_limit hQ hm ha he'
  have hz : Tendsto (fun x => x * pfOperator k Q g x⁻¹ / x ^ ((meromorphicOrderAt
      (fun x : ℂ => g x⁻¹) 0).untop₀)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' (he.mono fun x hx => ?_)
    simp [hx]
  exact (mul_ne_zero (indicial_int_ne_zero hk _) ha0) (tendsto_nhds_unique hl hz)

end HeunSpectralTrees.Periods

