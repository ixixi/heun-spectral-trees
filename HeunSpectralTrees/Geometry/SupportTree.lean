module

public import HeunSpectralTrees.Geometry.Winding
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Connected.Basic

/-! # The counting argument on the support of an atomless probability

Open edges are subsets of the support, and openness is relative to the support.
Vertices can include auxiliary subdivision points. Strict positivity of each edge
mass and the total-mass identity are consequences, not input data.
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped Function

namespace HeunSpectralTrees.Geometry

variable {X V E : Type*} [TopologicalSpace X]

section
variable [MeasurableSpace X] [HereditarilyLindelofSpace X]
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- Every nonempty relatively open part of the support carries positive mass. -/
theorem relative_mass_pos {s : Set X} (hs : s.Nonempty)
    (ho : ∃ U, IsOpen U ∧ s = U ∩ μ.support) :
    0 < μ.real s := by
  obtain ⟨U, hU, rfl⟩ := ho
  obtain ⟨x, hx, hxs⟩ := hs
  have hp := (Measure.mem_support_iff_forall x).mp hxs _ (hU.mem_nhds hx)
  have he : U ∩ μ.support =ᵐ[μ] U := by
    filter_upwards [(show ∀ᵐ y ∂μ, y ∈ μ.support from Measure.support_mem_ae)] with y hy
    exact propext ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩
  rw [measureReal_congr he]
  exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)

/-- A missing isolated point cannot be hidden among the vertices. -/
theorem support_no_open_singleton [NullSingletonClass μ] {x : X} (hx : x ∈ μ.support)
    {U : Set X} (hU : IsOpen U) (hu : x ∈ U) : ∃ y ∈ U ∩ μ.support, y ≠ x := by
  by_contra hn
  have he : ({x} : Set X) = U ∩ μ.support := by
    ext y
    constructor
    · rintro rfl
      exact ⟨hu, hx⟩
    · intro hy
      exact mem_singleton_iff.mpr (Classical.byContradiction fun h => hn ⟨y, hy, h⟩)
  have hp := relative_mass_pos (μ := μ) (singleton_nonempty x) ⟨U, hU, he⟩
  simp [measureReal_def] at hp

/-- The vertices, including all added subdivision points, have mass zero. -/
theorem sum_open_arc_mass [OpensMeasurableSpace X] [NullSingletonClass μ]
    [Finite V] [Fintype E] (p : V → X) (arc : E → Set X)
    (hcov : μ.support = range p ∪ ⋃ e, arc e)
    (ho : ∀ e, ∃ U, IsOpen U ∧ arc e = U ∩ μ.support)
    (hd : Pairwise (Disjoint on arc)) :
    ∑ e, μ.real (arc e) = 1 := by
  have hm (e : E) : MeasurableSet (arc e) := by
    obtain ⟨U, hU, he⟩ := ho e
    rw [he]
    exact hU.measurableSet.inter Measure.isClosed_support.measurableSet
  have he : (⋃ e, arc e) =ᵐ[μ] univ := by
    filter_upwards [(show ∀ᵐ y ∂μ, y ∈ μ.support from Measure.support_mem_ae),
      (finite_range p).countable.ae_notMem μ] with x hx hn
    rw [hcov] at hx
    exact propext ⟨fun _ => mem_univ x, fun _ => Or.resolve_left hx hn⟩
  rw [← measureReal_iUnion_fintype hd hm, measureReal_congr he, probReal_univ]

end

/-- Connectedness passes from the incidence graph to the topological support.
It suffices to join the endpoints inside the closure of each open arc. -/
theorem connected_union_of_incidence
    (src dst : E → V) (p : V → X) (arc : E → Set X)
    {s : Set X} (hclosed : IsClosed s) (hcov : s = range p ∪ ⋃ e, arc e)
    (hpre : ∀ e, IsPreconnected (arc e))
    (hs : ∀ e, p (src e) ∈ closure (arc e))
    (ht : ∀ e, p (dst e) ∈ closure (arc e))
    (hg : (incidenceGraph src dst).Connected) : IsConnected s := by
  obtain ⟨v, hv⟩ := (connected_iff_exists_forall_reachable _).mp hg
  have hp (w : V) : p w ∈ s := by rw [hcov]; exact Or.inl ⟨w, rfl⟩
  have hs' (e : E) : closure (arc e) ⊆ s := by
    apply closure_minimal _ hclosed
    intro x hx
    rw [hcov]
    exact Or.inr (mem_iUnion.mpr ⟨e, hx⟩)
  have step (w u : V) (hw : p w ∈ connectedComponentIn s (p v))
      (ha : (incidenceGraph src dst).Adj w u) :
      p u ∈ connectedComponentIn s (p v) := by
    rw [connectedComponentIn_eq hw]
    obtain ⟨⟨e, he⟩, _⟩ := (fromEdgeSet_adj _).mp ha
    rcases Sym2.eq_iff.mp he with ⟨a, b⟩ | ⟨a, b⟩
    · rw [← a, ← b]
      exact (hpre e).closure.subset_connectedComponentIn (hs e) (hs' e) (ht e)
    · rw [← a, ← b]
      exact (hpre e).closure.subset_connectedComponentIn (ht e) (hs' e) (hs e)
  have hverts (w : V) : p w ∈ connectedComponentIn s (p v) := by
    have hwalk := (reachable_iff_reflTransGen _ _).mp (hv w)
    clear hv
    induction hwalk with
    | refl => exact mem_connectedComponentIn (hp v)
    | tail _ ha ih => exact step _ _ ih ha
  have he : connectedComponentIn s (p v) = s := by
    refine (connectedComponentIn_subset _ _).antisymm ?_
    intro x hx
    rw [hcov] at hx
    rcases hx with ⟨w, rfl⟩ | hx
    · exact hverts w
    · obtain ⟨e, he⟩ := mem_iUnion.mp hx
      rw [connectedComponentIn_eq (hverts (src e))]
      exact (hpre e).closure.subset_connectedComponentIn (hs e) (hs' e) (subset_closure he)
  exact he ▸ (isConnected_connectedComponentIn_iff.mpr (hp v))

/-- The topological and combinatorial conclusions for a decomposed support.
The two endpoint limits are outgoing, even for arcs with coincident endpoints. -/
theorem support_tree_of_winding
    [MeasurableSpace X] [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    [Fintype V] [Fintype E] [DecidableEq V]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (src dst : E → V) (p : V → X) (arc : E → Set X)
    (hcov : μ.support = range p ∪ ⋃ e, arc e)
    (ho : ∀ e, ∃ U, IsOpen U ∧ arc e = U ∩ μ.support)
    (hd : Pairwise (Disjoint on arc))
    (hpre : ∀ e, IsPreconnected (arc e))
    (hs : ∀ e, p (src e) ∈ closure (arc e))
    (ht : ∀ e, p (dst e) ∈ closure (arc e))
    (b c : E → ℝ) (hb : ∀ e, 0 ≤ b e) (hc : ∀ e, 0 ≤ c e)
    (hedge : ∀ e, b e + c e = 1 + μ.real (arc e))
    (hq : ∀ v, winding src dst b c v = 1) :
    IsConnected μ.support ∧ (incidenceGraph src dst).IsTree ∧
      (∀ e, src e ≠ dst e) ∧ Function.Injective fun e => s(src e, dst e) := by
  have hm (e : E) : 0 < μ.real (arc e) := by
    apply relative_mass_pos _ (ho e)
    by_contra h
    have := hs e
    simp [Set.not_nonempty_iff_eq_empty.mp h] at this
  have htree := tree_of_winding src dst b c (fun e => μ.real (arc e)) hb hc hm
    (sum_open_arc_mass p arc hcov ho hd) hedge hq
  exact ⟨connected_union_of_incidence src dst p arc Measure.isClosed_support hcov
    hpre hs ht htree.1.connected, htree⟩

end HeunSpectralTrees.Geometry
