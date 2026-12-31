module

public import HeunSpectralTrees.Selection.GlueFibre

/-!
# Transport of a singleton fibre away from the boundary image
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {U V : Set ℂ} {P : ℂ → ℂ} {y z : ℂ}

theorem ProperChart.frequently_single (h : ProperChart U P)
    (hi : ∀ z ∈ closure U, P z = y → z ∈ U)
    (hs : ∃ᶠ q in 𝓝 y, SingleFibre U P q) : SingleFibre U P y := by
  have hx : ∃ z ∈ U, P z = y := by
    by_contra hn
    apply hs
    have hc := h.control (V := ∅) isOpen_empty
      (fun w hw he ↦ (hn ⟨w,hi w hw he,he⟩).elim)
    filter_upwards [hc] with q hq hq'
    obtain ⟨w,⟨hw,he⟩,_⟩ := hq'
    exact hq w (subset_closure hw) he
  obtain ⟨z,hz,he⟩ := hx
  obtain ⟨G,hG,hg,_,hr⟩ := h.inverse hz he
  refine ⟨z,⟨hz,he⟩,?_⟩
  rintro w ⟨hw,he'⟩
  obtain ⟨H,hH,hh,_,hr'⟩ := h.inverse hw he'
  by_contra hn
  apply hs
  have hne : H y ≠ G y := by rwa [hg,hh]
  filter_upwards [hr,hr',(hH.continuousAt.ne_iff_eventually_ne hG.continuousAt).mp hne]
    with q hq hq' hq'' hq₀
  exact hq'' (ExistsUnique.unique hq₀ hq' hq)

theorem ProperChart.single_over (h : ProperChart U P) (hV : IsPreconnected V)
    (hi : ∀ q ∈ V, ∀ z ∈ closure U, P z = q → z ∈ U)
    (hy : y ∈ V) (hs : SingleFibre U P y) :
    ∀ q ∈ V, SingleFibre U P q := by
  let D := {q | SingleFibre U P q}
  have hsub : V ⊆ interior D := by
    refine hV.subset_of_closure_inter_subset isOpen_interior
      ⟨y,hy,mem_interior_iff_mem_nhds.mpr (h.surround (hi _ hy) hs)⟩ ?_
    rintro q ⟨hq,hq'⟩
    have hfreq : ∃ᶠ u in 𝓝 q, SingleFibre U P u := by
      intro hn
      obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hq _ hn
      exact hv (show v ∈ D from interior_subset hv')
    exact mem_interior_iff_mem_nhds.mpr
      (h.surround (hi _ hq') (h.frequently_single (hi _ hq') hfreq))
  exact fun x h ↦ show x ∈ D from interior_subset (hsub h)

end HeunSpectralTrees.Selection
