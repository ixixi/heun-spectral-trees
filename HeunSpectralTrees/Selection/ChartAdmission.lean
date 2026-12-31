module

public import HeunSpectralTrees.Selection.ChartSplice
public import HeunSpectralTrees.Selection.ChartHigh

/-!
# Every auxiliary probability gives a tie
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t x : ℂ} {μ : ProbabilityMeasure ℂ} {r : ℝ}

theorem auxiliary_level_cost (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (x : ℂ) :
    ∀ᶠ L in atTop, distanceTo k Q t x (highLevel k Q t L) = L - auxiliaryPotential μ x := by
  filter_upwards [auxiliary_high_iff hk hd hQ hm hs he,eventually_regularLevel hk hd hQ t,
    eventually_ge_atTop (auxiliaryPotential μ x)] with L hl hL hx
  obtain ⟨y,hy,hy'⟩ := auxiliary_ascent hk hd hQ hm hs he x (sub_nonneg.mpr hx)
  obtain ⟨z,hz,hz'⟩ := compact_nearest hk hd hm t x hL.2.2 hL.2.1
  have hh : y ∈ highLevel k Q t L := (hl y).mpr (by linarith)
  apply le_antisymm ((distanceTo_le_point hk hd hm t x hh).trans_eq hy)
  rw [hz',← (hl z).mp hz]
  exact auxiliaryPotential_diff hk hd hm hs he x z

theorem auxiliaryPotential_metricHeight (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    auxiliaryPotential μ t = metricHeight k Q t := by
  obtain ⟨L,hL,h⟩ := ((eventually_regularLevel hk hd hQ t).and
    (auxiliary_level_cost hk hd hQ hm hs he t)).exists
  rw [hL.height hk hd hQ hm,levelCost,h]
  ring

theorem shortest_ray_through (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hr : 0 ≤ r) (hx : distanceTo k Q t t {x} = r)
    (hx' : auxiliaryPotential μ x = auxiliaryPotential μ t+r) :
    ∃ γ : ℝ → ℂ, IsShortestRay k Q t γ ∧ γ r = x := by
  obtain ⟨γ,hγ,h₀,hdist,hcal⟩ := auxiliary_ray_through hk hd hQ hm hs he hr hx hx'
  refine ⟨γ,⟨h₀,continuous_arclength hk hd hm h₀ hdist,hdist,?_⟩,hγ⟩
  filter_upwards [auxiliary_high_iff hk hd hQ hm hs he,auxiliary_level_cost hk hd hQ hm hs he t,
    (levelCost_tendsto hk hd hQ hm t).eventually (eventually_ge_atTop r)] with L hL hl hr'
  apply (hL _).mpr
  change r ≤ distanceTo k Q t t (highLevel k Q t L) at hr'
  rw [hcal _ hr',hl]
  ring

/-- The implication used for spectral exclusion. It does not require a support
or convex-hull hypothesis beyond compact support of the auxiliary probability. -/
theorem tie_of_auxiliary (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    IsTie k Q t := by
  obtain ⟨r,hr,x,y,hxy,hx,hy⟩ := (eventually_mem_set.mpr
    (self_mem_nhdsWithin (s := Ioi (0:ℝ))) |>.and (moving_ascent_pair hk hd hm ht hs he)).exists
  obtain ⟨γ,hγ,hγ'⟩ := shortest_ray_through hk hd hQ hm hs he (le_of_lt hr) hx.1 hx.2
  obtain ⟨δ,hδ,hδ'⟩ := shortest_ray_through hk hd hQ hm hs he (le_of_lt hr) hy.1 hy.2
  exact ⟨γ,δ,hγ,hδ,fun h ↦ hxy (hγ'.symm.trans ((congrFun h r).trans hδ'))⟩

end HeunSpectralTrees.Selection
