module

public import HeunSpectralTrees.Geometry.TrialGrowth
public import HeunSpectralTrees.Geometry.TrialSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform exterior cost away from the cancelled tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem IsShortestRay.exterior_cost (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) {r : ℝ} (hr : 0 < r) :
    ∃ D > (0:ℝ), ∀ b : ℂ, ∀ s ≥ r, distanceTo k Q (ξ+b) (γ r) {γ s} ≤ s-r + D*‖b‖ := by
  let f := fun x : ℝ => x^(2:ℝ)/‖γ x-ξ‖
  have hc : ContinuousOn f (Ioi 0) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))).div
      (hγ.2.1.sub continuous_const).norm.continuousOn
      (fun _ hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hγ.regular hk hd hM hx).1))
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((hγ.growth_at_infinity hk hd hQ hM 2).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := r) (b := R)).bddAbove_image (hc.mono fun _ h => hr.trans_le h.1)
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have h₁ (x : ℝ) (hx : r ≤ x) : x^(2:ℝ)/‖γ x-ξ‖ ≤ C := by
    rcases le_total x R with h|h
    · exact (hB (mem_image_of_mem f (show x ∈ Icc r R from ⟨hx,h⟩))).trans (le_max_left _ _)
    · exact (hR x h).le.trans (le_max_right _ _)
  refine ⟨C*(r^((1:ℝ)-2)/(2-1)),by positivity,?_⟩
  intro b s hs
  exact (hγ.trial_segment hk hd hQ hM (by norm_num : (1:ℝ)<2) hC hr hs h₁ b).trans_eq (by ring)

end HeunSpectralTrees.Geometry
