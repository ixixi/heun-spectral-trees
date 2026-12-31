module

public import HeunSpectralTrees.Main.ArmCuts

/-! # Components after subdivision at finitely many vertices -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V s t : Set ℂ}

theorem subwindow {X U W : Set ℂ} (h : IsPreconnected X)
    (ho : relWindow U W) (hp : relWindow t W) (hu : X ⊆ U ∪ t)
    (hd : Disjoint U t) (hi : (X ∩ U).Nonempty) : X ⊆ U := by
  obtain ⟨A,hA,rfl⟩ := ho
  obtain ⟨B,hB,rfl⟩ := hp
  have hx : X ⊆ W := fun _ h ↦ (hu h).elim And.right And.right
  by_contra hn
  obtain ⟨x,hx₁,hx₂⟩ := not_subset.mp hn
  obtain ⟨y,hy₁,hy₂⟩ := hi
  obtain ⟨w,hw,ha,hb⟩ := h _ _ hA hB
    (fun _ h ↦ (hu h).imp And.left And.left)
    ⟨y,hy₁,hy₂.1⟩ ⟨x,hx₁,((hu hx₁).resolve_left hx₂).1⟩
  exact Set.disjoint_left.mp hd ⟨ha,hx hw⟩ ⟨hb,hx hw⟩

def Piece.start (e : Piece k Q μ V s) : ℂ := e.g.z e.i e.a
def Piece.stop (e : Piece k Q μ V s) : ℂ := e.g.z e.i e.b

theorem Piece.ends_ne (e : Piece k Q μ V s) : e.start ≠ e.stop := by
  intro h
  exact e.hab.ne (e.g.star.injective e.i ⟨e.ha.1.1,e.ha.1.2.trans_lt e.g.cut.2⟩
    ⟨e.hb.1.1,e.hb.1.2.trans_lt e.g.cut.2⟩ h)

theorem Piece.endpoint (e : Piece k Q μ V s) {x : ℂ} (hx : x ∈ V) :
    x ∈ _root_.closure s ↔ x = e.start ∨ x = e.stop := by
  rw [e.closure]
  refine ⟨?_,fun h ↦ h.elim (fun he ↦ ⟨e.a,left_mem_Icc.mpr e.hab.le,he.symm⟩)
    (fun he ↦ ⟨e.b,right_mem_Icc.mpr e.hab.le,he.symm⟩)⟩
  rintro ⟨u,hu,rfl⟩
  rcases hu.1.eq_or_lt with h|h
  · exact Or.inl (congrArg _ h.symm)
  rcases hu.2.eq_or_lt with h'|h'
  · exact Or.inr (congrArg _ h')
  exact (Set.disjoint_left.mp e.avoid (e.arc.ge ⟨u,⟨h,h'⟩,rfl⟩) hx).elim

theorem Piece.subset (e : Piece k Q μ V s) : s ⊆ spectralTree k Q \ V := by
  obtain ⟨U,hU,h⟩ := e.window
  exact fun _ hx ↦ ⟨(show _ ∈ U ∩ spectralTree k Q from h ▸ hx).2,Set.disjoint_left.mp e.avoid hx⟩

theorem Piece.maximal (e : Piece k Q μ V s)
    (hc : IsPreconnected t) (ht : t ⊆ spectralTree k Q \ V) (hi : (t ∩ s).Nonempty) :
    t ⊆ s := by
  apply subwindow hc e.window ⟨(_root_.closure s)ᶜ,isClosed_closure.isOpen_compl,rfl⟩
    _ (Set.disjoint_left.mpr fun _ h h' ↦ h'.1 (subset_closure h)) hi
  intro x hx
  by_cases h : x ∈ _root_.closure s
  · left
    rw [e.closure] at h
    obtain ⟨u,hu,rfl⟩ := h
    have ha : e.a < u := hu.1.lt_of_ne (fun h ↦
      (ht hx).2 (by rw [← h]; exact e.ha.2))
    have hb : u < e.b := hu.2.lt_of_ne (fun h ↦
      (ht hx).2 (by rw [h]; exact e.hb.2))
    exact e.arc.ge ⟨u,⟨ha,hb⟩,rfl⟩
  exact Or.inr ⟨h,(ht hx).1⟩

theorem Piece.eq_of_common (e : Piece k Q μ V s) (f : Piece k Q μ V t)
    {x : ℂ} (hx : x ∈ s) (hy : x ∈ t) : s = t :=
  (f.maximal e.connected e.subset ⟨x,hx,hy⟩).antisymm
    (e.maximal f.connected f.subset ⟨x,hy,hx⟩)

end HeunSpectralTrees.Planar
