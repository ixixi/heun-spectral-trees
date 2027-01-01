module

public import HeunSpectralTrees.Selection.GlueCover

@[expose] public section

/-! # A single transfer on the plane compatible with each labelled seam -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

structure MatchedFans (X Y : Fin (k+1) → ℂ) (γ δ : Fin (k+1) → ℝ → ℂ) : Prop where
  source : Fan X γ
  target : Fan Y δ
  equal : ∀ i, terminalCoefficient (γ i) = terminalCoefficient (δ i)

variable (h : MatchedFans X Y γ δ)
include h

theorem MatchedFans.swap : MatchedFans Y X δ γ :=
  ⟨h.target,h.source,fun i ↦ (h.equal i).symm⟩

theorem MatchedFans.width (i : Fin (k+1)) :
    seamWidth (pairAt γ i) = seamWidth (pairAt δ i) := by
  simp [seamWidth,pairAt,terminalDirection,h.equal]

theorem MatchedFans.meeting {u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (he : γ j s = γ l u) : δ j s = δ l u := by
  have hsu := (h.source.ray j).same_time (h.source.ray l) hs hu he
  subst u
  rcases hs.eq_or_lt with hs|hs
  · subst s
    rw [(h.target.ray j).1 0 le_rfl,(h.target.ray l).1 0 le_rfl]
  have hh := (h.source.ray j).eq_of_meeting (h.source.ray l) h.source.pos
    (natDegree_rootPolynomial X) h.source.mult hs hs he
  have hr := (h.target.ray j).eq_of_terminal (h.target.ray l) h.target.pos
    (natDegree_rootPolynomial Y) (monic_rootPolynomial Y) h.target.mult
    (by rw [terminalDirection,terminalDirection,← h.equal,← h.equal,hh])
  rw [hr]

def MatchedFans.inside (i : Fin (k+1)) :=
  (h.source.adjacent i).chart.transfer (h.target.adjacent i).chart

theorem MatchedFans.at_point (z : ℂ) :
    ∃ y, (∀ i, z ∈ pairSector (pairAt γ i) → y = h.inside i z) ∧
      (∀ i s, 0 ≤ s → γ i s = z → y = δ i s) := by
  rcases fan_cases h.source z with ⟨i,hi⟩|⟨i,s,hs,rfl⟩
  · have hn := sector_off_rays h.source hi
    refine ⟨h.inside i z,fun j hj ↦ ?_,fun j u _ e ↦ (hn j ⟨u,e⟩).elim⟩
    rw [h.source.unique_sector hn hi hj]
  exact ⟨δ i s,fun j hj ↦ (sector_off_rays h.source hj i ⟨s,rfl⟩).elim,
    fun j u hu he ↦ h.meeting hs hu he.symm⟩

def MatchedFans.plane (z : ℂ) := (h.at_point z).choose

theorem MatchedFans.plane_inside (hz : z ∈ pairSector (pairAt γ j)) :
    h.plane z = h.inside j z :=
  (h.at_point z).choose_spec.1 j hz

theorem MatchedFans.plane_on_ray (j : Fin (k+1)) (hs : 0 ≤ s) :
    h.plane (γ j s) = δ j s :=
  (h.at_point (γ j s)).choose_spec.2 j s hs rfl

theorem MatchedFans.plane_zero : h.plane 0 = 0 := by
  have he := h.plane_on_ray 0 (le_refl 0)
  rwa [(h.source.ray 0).1 0 le_rfl,(h.target.ray 0).1 0 le_rfl] at he

theorem MatchedFans.plane_left : Function.LeftInverse h.swap.plane h.plane := by
  intro z
  rcases fan_cases h.source z with ⟨j,hj⟩|⟨j,s,hs,rfl⟩
  · let c := (h.source.adjacent j).chart
    let d := (h.target.adjacent j).chart
    obtain ⟨hm,he⟩ := c.transfer_spec d (h.width j) hj
    rw [h.plane_inside hj]
    change h.swap.plane (c.transfer d z) = z
    rw [h.swap.plane_inside hm]
    obtain ⟨hm',he'⟩ := d.transfer_spec c (h.width j).symm hm
    exact c.bijective.injOn hm' hj (he'.trans he)
  · rw [h.plane_on_ray j hs]
    exact h.swap.plane_on_ray j hs

end HeunSpectralTrees.Selection
