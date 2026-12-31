module

public import HeunSpectralTrees.Main.ArmDegree
public import HeunSpectralTrees.Main.CornerChart

/-! # Ordinary points of the edges and leaves of the tree -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V s : Set ℂ} {t : ℂ}

theorem OrientedPair.card {v : ℂ} {γ δ : ℝ → ℂ} (h : OrientedPair k Q t v γ δ) :
    Nat.card (LocalRay k Q t) = 2 := by
  let f : Bool → LocalRay k Q t := fun x ↦ if x then leftIndex h else rightIndex h
  have hi : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f,h.index_ne,h.index_ne.symm]
  have hs : Function.Surjective f := by
    intro i
    rcases h.cases i with hi'|hi'
    · exact ⟨true,hi'.symm⟩
    · exact ⟨false,hi'.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  simp

theorem Piece.ordinary (e : Piece k Q μ V s) (ht : t ∈ s) :
    Q.eval t ≠ 0 ∧ Nat.card (LocalRay k Q t) = 2 := by
  obtain ⟨x,hx,rfl⟩ := e.arc.le ht
  obtain ⟨_,_,hp,_⟩ := e.g.star.pairs e.i
  have h := hp x ⟨e.ha.1.1.trans_lt hx.1,(hx.2.trans_le e.hb.1.2).trans e.g.cut.2⟩
  exact ⟨h.regular,h.card⟩

theorem Piece.regular (e : Piece k Q μ V s) {x : ℝ} (hx : x ∈ Ioo e.a e.b) :
    AnalyticAt ℝ (e.g.z e.i) x ∧ deriv (e.g.z e.i) x ≠ 0 := by
  have hr : x ∈ Ioo 0 e.g.r :=
    ⟨e.ha.1.1.trans_lt hx.1,(hx.2.trans_le e.hb.1.2).trans e.g.cut.2⟩
  obtain ⟨_,_,hp,_⟩ := e.g.star.pairs e.i
  exact ⟨e.g.star.analytic _ _ hr,fun h ↦ by have := (hp x hr).negative; simp [h] at this⟩

theorem Subdivision.roots (D : Subdivision k Q μ V) (hQ : Q.Monic) :
    (Q.roots.toFinset : Set ℂ) ⊆ V := by
  intro t ht
  by_contra hn
  obtain ⟨s,hs⟩ := D.covered t ⟨Or.inl ht,hn⟩
  exact ((edge s).ordinary hs).1 ((mem_roots hQ.ne_zero).mp (Multiset.mem_toFinset.mp ht))

theorem one_ray_root (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (ht : t ∈ spectralTree k Q)
    (ha : Nat.card (LocalRay k Q t) = 1) : t ∈ Q.roots.toFinset := by
  rcases ht with ht|⟨he,γ,δ,hγ,hδ,hne⟩
  · exact ht
  have : Finite (LocalRay k Q t) := (shortestRay_count hk hd hQ hm he).2.1
  let := Fintype.ofFinite (LocalRay k Q t)
  rw [Nat.card_eq_fintype_card] at ha
  have hh : 1 < Fintype.card (LocalRay k Q t) :=
    Fintype.one_lt_card_iff.mpr ⟨⟨γ,hγ⟩,⟨δ,hδ⟩,fun h ↦ hne (congrArg Subtype.val h)⟩
  exact (hh.ne ha.symm).elim

end HeunSpectralTrees.Planar
