module

public import HeunSpectralTrees.Selection.GlueTransport

/-!
# Passing to the boundary in inverse flat coordinates
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {U V : Set ℂ} {a t z c : ℂ} {B G g H : ℂ → ℂ}

theorem SectorDevelopment.trace_tendsto (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hx : z ∈ closure U) (hp : SidePatch U z)
    (ht : z ≠ t) (hq : Q.eval z ≠ 0) :
    Tendsto (tipField a B G) (𝓝[U] z) (𝓝 (innerTrace U (tipField a B G) z)) := by
  obtain ⟨F,_,hF⟩ := regular_coordinate hk ht hq
  have ha : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (hF.mono fun _ hx ↦ by obtain ⟨⟨_,_,d,hd,_⟩,_⟩ := hx; exact hd.differentiableAt)
  have hf : ∀ᶠ y in 𝓝 z, flatBranch k Q t F y := by
    filter_upwards [ha.eventually_analyticAt,hF,continuousAt_id.eventually_ne ht,
      Q.continuous.continuousAt.eventually_ne hq] with y hy hy' hy₀ hy₁
    exact ⟨hy₀,hy₁,hy,hy'.2⟩
  obtain ⟨d,hd⟩ := h.field_extension hk hx hp hf
  let f := fun y ↦ (F y + d) / deriv F y
  have hc : ContinuousAt f z := (ha.continuousAt.add continuousAt_const).div
    ha.deriv.continuousAt (hf.self_of_nhds.nonzero hk)
  rw [innerTrace_eq hx hc hd]
  exact (hc.continuousWithinAt (s := U)).tendsto.congr' (show tipField a B G =ᶠ[𝓝[U] z] f from hd).symm

theorem SectorDevelopment.map_boundary (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hs : MapsTo g V U) (hz : z ∈ closure V)
    (hp : SidePatch U (g z)) (hf : flatImage k Q t g H z)
    (hc : ∀ w ∈ V, tipField a B G (g w) * deriv H w / deriv g w = H w + c) :
    innerTrace U (tipField a B G) (g z) * deriv H z / deriv g z = H z + c := by
  have : (𝓝[V] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hn := hf.nonzero hk
  obtain ⟨hg,hh,ht,hq,_⟩ := hf
  have hx := mem_closure_of_tendsto (hg.continuousAt.continuousWithinAt (s := V)).tendsto
    (show ∀ᶠ w in 𝓝[V] z, g w ∈ U from (show ∀ᶠ x in 𝓝[V] z, x ∈ V from self_mem_nhdsWithin).mono fun _ hw ↦ hs hw)
  have ht' := (h.trace_tendsto hk hx hp ht hq).comp (tendsto_nhdsWithin_iff.mpr
    ⟨hg.continuousAt.continuousWithinAt.tendsto,
      show ∀ᶠ w in 𝓝[V] z, g w ∈ U from (show ∀ᶠ x in 𝓝[V] z, x ∈ V from self_mem_nhdsWithin).mono fun _ hw ↦ hs hw⟩)
  have h₁ := (ht'.mul hh.deriv.continuousAt.continuousWithinAt.tendsto).div
    hg.deriv.continuousAt.continuousWithinAt.tendsto hn
  apply tendsto_nhds_unique h₁
  exact (hh.continuousAt.continuousWithinAt.tendsto.add_const c).congr'
    ((show ∀ᶠ x in 𝓝[V] z, x ∈ V from self_mem_nhdsWithin).mono fun w hw ↦ (hc w hw).symm)

end HeunSpectralTrees.Selection

