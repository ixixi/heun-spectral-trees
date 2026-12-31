module

public import HeunSpectralTrees.Selection.BarrierCost
public import HeunSpectralTrees.Geometry.ExactEscape
import Mathlib.Tactic.Linarith

/-!
# A uniform lower bound for the height on a normalized configuration
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

theorem normalized_height_lower {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, ∀ ξ : Fin (k+1) → ℂ,
      (∀ z, (rootPolynomial ξ).rootMultiplicity z < k) →
      (∀ j, ‖ξ j‖ ≤ 1) → (∃ j, ‖ξ j‖ = 1) →
      C ≤ metricHeight k (rootPolynomial ξ) 0 := by
  obtain ⟨c,hc,hdir⟩ := trial_direction k
  refine ⟨-radialBound k c,fun ξ hm hb hξ ↦ ?_⟩
  obtain ⟨d,hd,hsep⟩ := hdir ξ
  let g := fun r : ℝ ↦ (r:ℂ) * d
  have hfar : Tendsto (fun r ↦ ‖g r‖) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ h ↦ (radial_norm hd h).symm)
  have hQ := monic_rootPolynomial ξ
  have hdeg := natDegree_rootPolynomial ξ
  have he := endHeight_difference_log hk hdeg hQ 0 hfar
  have hl := he.sub_const (radialBound k c)
  rw [zero_sub] at hl
  apply le_of_tendsto hl
  filter_upwards [regular_at_infinity hk hdeg hQ 0 hfar,eventually_ge_atTop 2] with r hr hr'
  have hz : g r ∈ highLevel k (rootPolynomial ξ) 0 (endHeight k (rootPolynomial ξ) 0 (g r)) :=
    ⟨hr.1,rfl⟩
  have hh := hr.2.height hk hdeg hQ hm
  have h := (distanceTo_le_point hk hdeg hm (0:ℂ) 0 hz).trans
    (radial_trial_cost hk hd hc hsep hb hξ hr')
  unfold levelCost at hh
  rw [show ‖g r‖ = r from radial_norm hd (by linarith)]
  linarith

end HeunSpectralTrees.Selection
