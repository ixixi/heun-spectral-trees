module

public import HeunSpectralTrees.Main.ArmComponents

/-! # A finite set of vertices and all its open edge components -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}

def edgeSet (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) : Set (Set ℂ) :=
  {s | Nonempty (Piece k Q μ V s)}

def edge (s : edgeSet k Q μ V) : Piece k Q μ V s.val := Classical.choice s.property

structure Subdivision (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (V : Set ℂ) : Prop where
  finite : V.Finite
  subset : V ⊆ spectralTree k Q
  covered : ∀ x ∈ spectralTree k Q \ V, ∃ s : edgeSet k Q μ V, x ∈ s.val

theorem exists_subdivision (G : ∀ ξ ∈ spectralTree k Q, Chart k Q μ ξ)
    (hc : IsCompact (spectralTree k Q)) : ∃ V, Subdivision k Q μ V := by
  obtain ⟨W,hW⟩ := finite_marks G hc
  refine ⟨⋃ p ∈ W, (G p p.property).ends,⟨?_,?_,?_⟩⟩
  · exact W.finite_toSet.biUnion (fun p _ ↦ (G p p.property).ends_finite)
  · exact iUnion₂_subset fun p _ ↦ (G p p.property).ends_subset p.property
  · rintro x ⟨hx,hx'⟩
    obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp (hW hx)

    have hf : (⋃ p ∈ W, (G p p.property).ends).Finite :=
      W.finite_toSet.biUnion (fun p _ ↦ (G p p.property).ends_finite)
    obtain ⟨s,hs,e,_⟩ := (G p p.property).split_at hf
      (fun y hy ↦ mem_iUnion₂.mpr ⟨p,hp,hy⟩) hc hx hx'
    exact ⟨⟨s,⟨e⟩⟩,hs⟩

theorem Subdivision.covers (D : Subdivision k Q μ V) :
    spectralTree k Q = range (Subtype.val : V → ℂ) ∪ ⋃ s : edgeSet k Q μ V, s.val := by
  rw [Subtype.range_coe]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset D.subset (iUnion_subset (fun s _ h ↦ ((edge s).subset h).1)))
  by_cases hv : x ∈ V
  · exact Or.inl hv
  · exact Or.inr (mem_iUnion.mpr (D.covered x ⟨hx,hv⟩))

theorem edge_disjoint :
    Pairwise (Disjoint on (fun s : edgeSet k Q μ V ↦ s.val)) := by
  intro s t h
  exact disjoint_left.mpr fun _ hx hy ↦ h (Subtype.ext ((edge s).eq_of_common (edge t) hx hy))

def edgeStart (s : edgeSet k Q μ V) : V := ⟨(edge s).start,(edge s).ha.2⟩
def edgeStop (s : edgeSet k Q μ V) : V := ⟨(edge s).stop,(edge s).hb.2⟩

theorem edge_ends_ne (s : edgeSet k Q μ V) : edgeStart s ≠ edgeStop s :=
  fun h ↦ (edge s).ends_ne (congrArg Subtype.val h)

theorem edge_endpoint (s : edgeSet k Q μ V) (v : V) :
    v.val ∈ closure s.val ↔ v = edgeStart s ∨ v = edgeStop s := by
  rw [(edge s).endpoint v.property]
  exact or_congr ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
    ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩

end HeunSpectralTrees.Planar
