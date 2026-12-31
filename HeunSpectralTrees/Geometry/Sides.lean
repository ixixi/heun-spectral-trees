module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Connected.Basic

/-! # Enclosed mass -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set MeasureTheory

/-- For any cut missing a connected support, the two sides cannot separate
the labelled roots. A Jordan polygon gives such a cut by its interior and
exterior. The labelled form keeps multiplicities. -/
theorem mass_of_cut {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [HereditarilyLindelofSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hc : IsPreconnected μ.support) (ξ : ι → X) (hr : ∀ i, ξ i ∈ μ.support)
    {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hs : μ.support ⊆ U ∪ V) :
    ((∀ i, ξ i ∈ U) ∧ μ.real U = 1) ∨ ((∀ i, ξ i ∉ U) ∧ μ.real U = 0) := by
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  rcases hc.subset_or_subset hu hv hd hs with hin | hout
  · have he : U =ᵐ[μ] univ := by
      filter_upwards [hae] with x hx
      exact propext ⟨fun _ => mem_univ x, fun _ => hin hx⟩
    exact Or.inl ⟨fun i => hin (hr i), (measureReal_congr he).trans probReal_univ⟩
  · have hn : ∀ x ∈ μ.support, x ∉ U :=
      fun _ hx h => Set.disjoint_left.mp hd h (hout hx)
    have he : U =ᵐ[μ] (∅ : Set X) := by
      filter_upwards [hae] with x hx
      exact propext ⟨fun hu' => (hn x hx hu').elim, fun h => h.elim⟩
    exact Or.inr ⟨fun i => hn _ (hr i), (measureReal_congr he).trans measureReal_empty⟩

end HeunSpectralTrees.Geometry
