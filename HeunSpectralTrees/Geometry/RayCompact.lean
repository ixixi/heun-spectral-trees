module

public import HeunSpectralTrees.Geometry.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compactness of marked geodesic rays and upper semicontinuity -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {a : ℂ}

theorem isClosed_shortestRay (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    IsClosed {p : ℂ × (ℝ → ℂ) | IsShortestRay k Q p.1 p.2} := by
  apply isClosed_of_closure_subset
  intro p hp
  have := mem_closure_iff_nhdsWithin_neBot.mp hp
  exact isShortestRay_of_tendsto hk hd hQ hm
    (continuous_fst.continuousWithinAt (s := {p : ℂ × (ℝ → ℂ) |
      IsShortestRay k Q p.1 p.2}) (x := p)).tendsto
    continuous_snd.continuousWithinAt.tendsto self_mem_nhdsWithin

theorem compact_ray_family (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (a : ℂ) :
    ∃ δ > (0:ℝ), IsCompact {p : ℂ × (ℝ → ℂ) |
      p.1 ∈ closedBall a δ ∧ IsShortestRay k Q p.1 p.2} := by
  obtain ⟨r,hr,hnear⟩ := uniform_disk hk hd hm a a zero_lt_one
  obtain ⟨η,hη,hcomp⟩ := compare_marks_additive hk hd hQ hm a zero_lt_one
  let δ := min 1 (min r η)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc := (isCompact_closedBall a δ).prod
    (isCompact_univ_pi (fun s : ℝ => compact_metric_ball hk hd hQ hm a a (2 + max 0 s)))
  refine ⟨δ,hδ,hc.of_isClosed_subset
    ((isClosed_closedBall.preimage continuous_fst).inter (isClosed_shortestRay hk hd hQ hm)) ?_⟩
  rintro ⟨t,γ⟩ ⟨ht,hγ⟩
  change IsShortestRay k Q t γ at hγ
  refine ⟨ht, fun s _ => ?_⟩
  change t ∈ closedBall a δ at ht
  rw [mem_closedBall,dist_eq_norm] at ht
  obtain ⟨ht₁,ht₂,ht₃⟩ := show ‖t-a‖ ≤ 1 ∧ ‖t-a‖ ≤ r ∧ ‖t-a‖ ≤ η by
    simpa only [δ,le_min_iff] using ht
  have hl := hnear t ht₁ t ht₂
  have hh : distanceTo k Q t t {γ s} = max 0 s := by
    rcases le_total 0 s with h|h
    · have hu := hγ.2.2.1 0 s le_rfl h
      simpa only [hγ.1 0 le_rfl,sub_zero,max_eq_right h] using hu
    · rw [hγ.1 s h,distanceTo_self,max_eq_left h]
  change distanceTo k Q a a {γ s} ≤ 2 + max 0 s
  linarith [hcomp t a ht₃ (by simpa using hη.le) (γ s),distanceTo_triangle hk hd hm t a t (γ s)]

theorem eventually_shortestRay_mem (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    {V : Set (ℂ × (ℝ → ℂ))} (ho : IsOpen V)
    (h : ∀ γ, IsShortestRay k Q a γ → (a,γ) ∈ V) :
    ∀ᶠ t in 𝓝 a, ∀ γ, IsShortestRay k Q t γ → (t,γ) ∈ V := by
  obtain ⟨δ,hδ,hc⟩ := compact_ray_family hk hd hQ hm a
  let S := {p : ℂ × (ℝ → ℂ) | p.1 ∈ closedBall a δ ∧ IsShortestRay k Q p.1 p.2}
  have hs : IsClosed (Prod.fst '' (S ∩ Vᶜ)) :=
    ((hc.inter_right ho.isClosed_compl).image continuous_fst).isClosed
  have ha : a ∈ (Prod.fst '' (S ∩ Vᶜ))ᶜ := by
    rintro ⟨⟨t,γ⟩,⟨⟨_,hγ⟩,hv⟩,ht⟩
    change t = a at ht
    subst t
    exact hv (h _ hγ)
  filter_upwards [closedBall_mem_nhds a hδ,hs.isOpen_compl.mem_nhds ha] with t ht hu γ hγ
  by_contra hv
  exact hu ⟨(t,γ),⟨⟨ht,hγ⟩,hv⟩,rfl⟩

end HeunSpectralTrees.Geometry
