module

public import HeunSpectralTrees.Main.ThreeProblems

@[expose] public section

/-! # Root counting and mass across boundaries disjoint from the spectral tree -/

noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Polynomial MeasureTheory Set Topology
variable {k : ℕ} {Q : ℂ[X]} {V : Set ℂ} {μ : ProbabilityMeasure ℂ}

open scoped Classical in
/-- For a polygon take U to be its interior. The same alternative holds for any
set whose frontier misses the tree, without regularity of the boundary. -/
theorem Planar.EmbeddedTree.enclosed (h : Planar.EmbeddedTree k Q (μ : Measure ℂ) V)
    (hs : (μ : Measure ℂ).support = spectralTree k Q)
    {U : Set ℂ} (hu : Disjoint (spectralTree k Q) (frontier U)) :
    ((Q.roots.filter (· ∈ U)) = Q.roots ∧ (μ : Measure ℂ) U = 1) ∨
    ((Q.roots.filter (· ∈ U)) = 0 ∧ (μ : Measure ℂ) U = 0) := by
  have hr : ∀ z ∈ Q.roots, z ∈ spectralTree k Q := fun z hz =>
    Or.inl (Multiset.mem_toFinset.mpr hz)
  have hc : spectralTree k Q ⊆ interior U ∪ interior Uᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hz h' => Set.disjoint_left.mp hu hz h'
  have hd : spectralTree k Q ∩ (interior U ∩ interior Uᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun _ hz => (interior_subset hz.2.2) (interior_subset hz.2.1)
  have ha : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ spectralTree k Q := by
    rw [← hs]
    exact Measure.support_mem_ae
  rcases isPreconnected_iff_subset_of_disjoint.mp h.connected.isPreconnected
    _ _ isOpen_interior isOpen_interior hc hd with h1|h0
  · left
    refine ⟨Multiset.filter_eq_self.mpr fun z hz => interior_subset (h1 (hr z hz)), ?_⟩
    rw [← measure_univ (μ := (μ : Measure ℂ))]
    apply measure_congr
    filter_upwards [ha] with x hx
    exact propext ⟨fun _ => trivial, fun _ => interior_subset (h1 hx)⟩
  · right
    refine ⟨Multiset.filter_eq_nil.mpr fun z hz => interior_subset (h0 (hr z hz)), ?_⟩
    exact measure_eq_zero_iff_ae_notMem.mpr (ha.mono fun _ hx => interior_subset (h0 hx))

end HeunSpectralTrees
