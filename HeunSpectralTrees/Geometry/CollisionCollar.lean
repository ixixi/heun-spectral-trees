module

public import HeunSpectralTrees.Geometry.HeightContinuity
public import HeunSpectralTrees.Geometry.Meeting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separating the early and late visits to a root neighborhood -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}

theorem collision_collar (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ξ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ r > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 ξ, ∀ γ, IsShortestRay k Q t γ →
      (∀ s ∈ Icc 0 L, ‖γ s-ξ‖ < R) ∧ ∀ s ≥ L, r < ‖γ s-ξ‖ := by
  obtain ⟨d,hd₀,he⟩ := positive_exit_cost k hQ.ne_zero ξ ξ hR
  let L := d/4
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨r,hr,hu⟩ := uniform_disk_diameter hk hd hm ξ ξ hl
  obtain ⟨δ,hδ,hh⟩ := compare_marks_additive hk hd hQ hm ξ hl
  refine ⟨r,hr,L,hl,?_⟩
  filter_upwards [ball_mem_nhds ξ (lt_min (lt_min hr hδ) zero_lt_one)] with t ht γ hγ
  rw [mem_ball,dist_eq_norm,lt_min_iff,lt_min_iff] at ht
  have hsmall := hu t ht.2.le t
  constructor
  · intro s hs
    by_contra! hg
    have h₁ : d ≤ distanceTo k Q ξ ξ {γ s} :=
      le_csInf (pathCosts_nonempty hk hd hm ξ ξ (γ s)) (he _ hg)
    have h₂ := hh t ξ ht.1.2.le (by simpa using hδ.le) (γ s)
    have h₃ := distanceTo_triangle hk hd hm t ξ t (γ s)
    rw [distanceTo_symm k Q t ξ t,hγ.time hs.1] at h₃
    have h₄ := hsmall ξ ht.1.1.le (by simpa using hr.le)
    linarith [hs.2,show d = 4*L by unfold L; linarith]
  · intro s hs
    by_contra! hg
    have h₁ := hsmall _ ht.1.1.le hg
    rw [hγ.time (hl.le.trans hs)] at h₁
    exact hs.not_gt h₁

end HeunSpectralTrees.Geometry
