module

public import HeunSpectralTrees.Main.TreeEdges
public import HeunSpectralTrees.Main.TreeLifts

/-! # The complement of a compact plane tree is connected -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter SimpleGraph
open scoped Function
variable {V E : Type*} [Fintype V] [Fintype E] {src dst : E → V}
    {p : V → ℂ} {γ : E → ℝ → ℂ} {T : Set ℂ}

theorem tree_complement (ht : (incidenceGraph src dst).IsTree)
    (hn : ∀ e, src e ≠ dst e) (hi : Function.Injective fun e ↦ s(src e,dst e))
    (hp : Function.Injective p)
    (hc : ∀ e, ContinuousOn (γ e) (Icc 0 1))
    (h₀ : ∀ e, γ e 0 = p (src e)) (h₁ : ∀ e, γ e 1 = p (dst e))
    (hv : ∀ e, Disjoint (γ e '' Ioo 0 1) (range p))
    (hd : Pairwise (Disjoint on (fun e ↦ γ e '' Ioo 0 1)))
    (hj : ∀ e, InjOn (γ e) (Ioo 0 1))
    (hT : T = range p ∪ ⋃ e, γ e '' Ioo 0 1) :
    IsPreconnected Tᶜ := by
  have hg : T = range p ∪ ⋃ e, γ e '' Icc 0 1 := by
    rw [hT]
    apply Subset.antisymm
    · exact union_subset_union_right _ (iUnion_mono fun _ ↦ image_mono Ioo_subset_Icc_self)
    apply union_subset subset_union_left
    refine iUnion_subset fun e ↦ ?_
    rintro _ ⟨u,⟨hu,hu'⟩,rfl⟩
    rcases hu.eq_or_lt with hu|hu
    · exact Or.inl ⟨src e,by rw [← hu,h₀]⟩
    rcases hu'.eq_or_lt with hu'|hu'
    · exact Or.inl ⟨dst e,by rw [hu',h₁]⟩
    exact Or.inr (mem_iUnion.mpr ⟨e,u,⟨hu,hu'⟩,rfl⟩)
  have hK : IsCompact T := by
    rw [hg]
    exact (finite_range p).isCompact.union
      (isCompact_iUnion (fun e ↦ isCompact_Icc.image_of_continuousOn (hc e)))
  apply complement_of_arguments hK
  intro x hx
  rw [hg] at hx
  obtain ⟨θ,φ,hθ,ha,hb,hφ,harg⟩ := compatible_arguments ht hn hi hc h₀ h₁
    (x := x) (fun v h ↦ hx (Or.inl ⟨v,h⟩))
    (fun e u hu h ↦ hx (Or.inr (mem_iUnion.mpr ⟨e,u,hu,h⟩)))
  obtain ⟨g,hg₁,hg₂⟩ := graph_coordinates hp h₀ h₁ hv hd hj ha hb
  refine ⟨g, graph_continuous hg hc (fun e ↦ (hφ e).congr (hg₂ e)),?_⟩
  rw [hg]
  rintro _ (⟨v,rfl⟩|he)
  · rw [hg₁,hθ]
  obtain ⟨e,u,hu,rfl⟩ := mem_iUnion.mp he
  rw [hg₂ e u hu,harg e u hu]

end HeunSpectralTrees.Planar
