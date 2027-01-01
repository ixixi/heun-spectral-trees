module

public import HeunSpectralTrees.Selection.GlueTwoSides
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

/-! # Removability of the common apex -/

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

variable (h : MatchedFans X Y γ δ)
include h

theorem MatchedFans.plane_regular (hz : z ≠ 0) :
    AnalyticAt ℂ h.plane z := by
  rcases fan_cases h.source z with ⟨j,hj⟩|⟨j,s,hs,rfl⟩
  · let c := (h.source.adjacent j).chart
    let d := (h.target.adjacent j).chart
    apply (c.transfer_analytic d (h.width j) hj).congr
    filter_upwards [(h.source.sector_open j).mem_nhds hj] with y hy
    exact (h.plane_inside hy).symm
  rcases hs.eq_or_lt with hs|hs
  · subst s
    exact (hz ((h.source.ray j).1 0 le_rfl)).elim
  exact h.plane_seam j hs

theorem MatchedFans.plane_entire : Differentiable ℂ h.plane := by
  have hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ h.plane z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (h.plane_regular hz).differentiableAt
  have hc : ContinuousAt h.plane 0 := by
    rw [ContinuousAt,h.plane_zero]
    apply _root_.tendsto_nhds.mpr
    intro V ho hv
    obtain ⟨W,hw,hw',hwv⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hv)
    have hu : ∀ᶠ y in 𝓝 (0:ℂ), ∀ j, y ∈ pairSector (pairAt γ j) → h.plane y ∈ W := by
      apply eventually_all.mpr
      intro j
      let c := (h.source.adjacent j).chart
      let d := (h.target.adjacent j).chart
      apply eventually_nhdsWithin_iff.mp
      filter_upwards [self_mem_nhdsWithin,(c.transfer_zero d (h.width j)).eventually hw]
        with y hy hy'
      rw [h.plane_inside hy]
      exact hy'
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
    rcases fan_cases h.source y with ⟨j,hj⟩|⟨j,s,hs,rfl⟩
    · exact hwv (hy.self_of_nhds j hj)
    rcases hs.eq_or_lt with hs|hs
    · subst s
      rw [(h.source.ray j).1 0 le_rfl]
      exact (show h.plane 0 ∈ V by rw [h.plane_zero]; exact hv)
    have hn : NeBot (𝓝[pairSector (pairAt γ j)] (γ j s)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (((h.source.adjacent j).edge false s hs).1)
    apply hwv
    apply hw'.mem_of_tendsto ((h.plane_seam j hs).continuousAt.continuousWithinAt
      (s := pairSector (pairAt γ j)))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds hy]
      with x hx hx'
    exact hx' j hx
  intro z
  rcases eq_or_ne z 0 with rfl|hz
  · exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc).differentiableAt
  exact (h.plane_regular hz).differentiableAt

end HeunSpectralTrees.Selection
