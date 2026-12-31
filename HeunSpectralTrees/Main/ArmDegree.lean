module

public import HeunSpectralTrees.Main.ArmCount

/-! # Vertex degree is the number of arms, including inserted vertices -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter MeasureTheory Polynomial SimpleGraph
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {μ : Measure ℂ} {V : Set ℂ}

theorem Flag.endpoints (f : Flag k Q μ V) :
    s(f.base,f.target) = s(edgeStart f.pathSet,edgeStop f.pathSet) := by
  cases f
  · rfl
  · exact Sym2.eq_swap

theorem Flag.adj (f : Flag k Q μ V) :
    (embeddedGraph k Q μ V).Adj f.base f.target := by
  refine (fromEdgeSet_adj _).mpr ⟨⟨f.pathSet,f.endpoints.symm⟩,?_⟩
  cases f with
  | inl s => exact edge_ends_ne s
  | inr s => exact (edge_ends_ne s).symm

theorem Flag.eq_of_target (hi : SimpleEdges k Q μ V) {f g : Flag k Q μ V}
    (h : f.base = g.base) (ht : f.target = g.target) : f = g := by
  apply Flag.ext h
  apply hi
  dsimp only
  rw [← f.endpoints,← g.endpoints,h,ht]

theorem flag_of_adj {v w : V} (h : (embeddedGraph k Q μ V).Adj v w) :
    ∃ f : Flag k Q μ V, f.base = v ∧ f.target = w := by
  obtain ⟨⟨e,he⟩,_⟩ := (fromEdgeSet_adj _).mp h
  rcases Sym2.eq_iff.mp he with a|a
  · exact ⟨Sum.inl e,a⟩
  · exact ⟨Sum.inr e,a.2,a.1⟩

theorem Subdivision.degree (D : Subdivision k Q μ V)
    (G : ∀ v : V, Chart k Q μ v.val) (hi : SimpleEdges k Q μ V) (v : V) :
    Nat.card ((embeddedGraph k Q μ V).neighborSet v) = (G v).d := by
  classical
  let u := D.order G
  let F (i : Fin (G v).d) := u.symm ⟨v,i⟩
  have hf (i : Fin (G v).d) : (F i).base = v := by
    have h : (F i).base = (u (F i)).1 := (tracks G (F i)).1
    rw [h]
    simp [F]
  let f (i : Fin (G v).d) : (embeddedGraph k Q μ V).neighborSet v :=
    ⟨(F i).target,show (embeddedGraph k Q μ V).Adj v (F i).target by
      have h := (F i).adj
      rw [hf] at h
      exact h⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have h := Flag.eq_of_target hi ((hf i).trans (hf j).symm)
      (show (F i).target = (F j).target from congrArg Subtype.val hij)
    exact Sigma.mk.inj_iff.mp (u.symm.injective h) |>.2 |> eq_of_heq
  have hsur : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨g,hv,hg⟩ := flag_of_adj hw
    have hb : (u g).1 = v := ((tracks G g).1.symm).trans hv
    obtain ⟨i,hi⟩ : ∃ i, u g = ⟨v,i⟩ := by
      generalize u g = a at hb ⊢
      cases a
      simp only at hb
      subst_vars
      exact ⟨_,rfl⟩
    have he : F i = g := by simp [F,← hi]
    exact ⟨i,Subtype.ext ((congrArg Flag.target he).trans hg)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj,hsur⟩),Nat.card_fin]

end HeunSpectralTrees.Planar
