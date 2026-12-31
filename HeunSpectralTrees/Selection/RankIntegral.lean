module

public import HeunSpectralTrees.Selection.RankShift
public import HeunSpectralTrees.Selection.RankVariation
public import HeunSpectralTrees.Periods.RayDecay

/-!
# Absolute integrability and evaluation of the parameter variation
-/

@[expose] public section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p v : Marked k} {γ : ℝ → ℂ}

theorem variation_integral (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (v : Marked k) :
    IntegrableOn (fun s ↦ fieldVariation p v (γ s)) (Ioi 0) ∧
      (∫ s in Ioi 0, fieldVariation p v (γ s)) =
        (∑ j, v.1 j * rayMoment γ (p.1 j)) - v.2 * rayMoment γ p.2 := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have h (j : Fin (k+1)) := (ray_moment_integrable hγ hk hd hQ hm
    (rank_root_off_ray hγ hk hm ht j)).const_mul (v.1 j)
  have hi := integrable_finsetSum Finset.univ (fun j _ ↦ h j)
  have ht' := (Periods.ray_moment_at_tip_integrable hγ hk hd hQ hm ht).const_mul v.2
  have hv (z : ℂ) : fieldVariation p v z =
      (∑ j, v.1 j * (1/(z-p.1 j))) - v.2 * (1/(z-p.2)) := by
    simp only [fieldVariation,← mul_div_assoc,mul_one]
  simp_rw [hv]
  refine ⟨hi.sub ht',?_⟩
  rw [integral_sub hi ht',integral_finsetSum _ (fun j _ ↦ h j)]
  simp only [integral_const_mul,rayMoment]

theorem variation_interval (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0) (v : Marked k) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun s ↦ fieldVariation p v (γ s)) volume x y :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
    ((variation_integral hγ hk hm ht v).1.mono_set fun _ h ↦ hx.trans_lt h.1)

end HeunSpectralTrees.Selection
