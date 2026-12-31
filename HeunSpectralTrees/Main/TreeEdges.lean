module

public import HeunSpectralTrees.Main.TreeBranch

/-! # Gluing angular coordinates across a finite embedded graph -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Set Filter
open scoped Function
variable {V E : Type*} {src dst : E → V} {p : V → ℂ} {γ : E → ℝ → ℂ}
    {θ : V → ℝ} {φ : E → ℝ → ℝ} {T : Set ℂ}

theorem graph_coordinates (hi : Function.Injective p)
    (h₀ : ∀ e, γ e 0 = p (src e)) (h₁ : ∀ e, γ e 1 = p (dst e))
    (hv : ∀ e, Disjoint (γ e '' Ioo 0 1) (range p))
    (hd : Pairwise (Disjoint on (fun e ↦ γ e '' Ioo 0 1)))
    (hj : ∀ e, InjOn (γ e) (Ioo 0 1))
    (ha : ∀ e, φ e 0 = θ (src e)) (hb : ∀ e, φ e 1 = θ (dst e)) :
    ∃ g : ℂ → ℝ, (∀ v, g (p v) = θ v) ∧
      ∀ e, ∀ u ∈ Icc (0:ℝ) 1, g (γ e u) = φ e u := by
  classical
  have h (z : ℂ) : ∃ r : ℝ, (∀ v, p v = z → r = θ v) ∧
      ∀ e, ∀ u ∈ Ioo (0:ℝ) 1, γ e u = z → r = φ e u := by
    by_cases hz : z ∈ range p
    · obtain ⟨v,rfl⟩ := hz
      refine ⟨θ v,fun w hw ↦ congrArg θ (hi hw.symm),?_⟩
      intro e u hu he
      exact (disjoint_left.mp (hv e) ⟨u,hu,he⟩ ⟨v,rfl⟩).elim
    by_cases he : ∃ e, z ∈ γ e '' Ioo 0 1
    · obtain ⟨e,u,hu,rfl⟩ := he
      refine ⟨φ e u,fun v h ↦ (hz ⟨v,h⟩).elim,?_⟩
      intro f t ht hft
      have hfe : f = e := by
        by_contra hn
        exact disjoint_left.mp (hd hn) ⟨t,ht,hft⟩ ⟨u,hu,rfl⟩
      subst f
      exact congrArg (φ e) (hj e hu ht hft.symm)
    exact ⟨0,fun v h ↦ (hz ⟨v,h⟩).elim,fun e u hu h ↦ (he ⟨e,u,hu,h⟩).elim⟩
  choose g hV hE using h
  have hV' (v : V) := hV (p v) v rfl
  refine ⟨g,hV',?_⟩
  rintro e u ⟨h,h'⟩
  rcases h.eq_or_lt with h|h
  · rw [← h,h₀,hV',ha]
  rcases h'.eq_or_lt with h'|h'
  · rw [h',h₁,hV',hb]
  exact hE _ _ _ ⟨h,h'⟩ rfl

theorem graph_continuous [Finite V] [Finite E] {g : ℂ → ℝ}
    (ht : T = range p ∪ ⋃ e, γ e '' Icc 0 1)
    (hc : ∀ e, ContinuousOn (γ e) (Icc 0 1))
    (hg : ∀ e, ContinuousOn (g ∘ γ e) (Icc 0 1)) :
    ContinuousOn g T := by
  rw [continuousOn_iff_isClosed]
  intro K hK
  refine ⟨T ∩ g ⁻¹' K,?_,by ext; simp; tauto⟩
  rw [ht, union_inter_distrib_right,iUnion_inter]
  refine ((finite_range p).inter_of_left _).isClosed.union (isClosed_iUnion_of_finite ?_)
  intro e
  rw [← image_inter_preimage]
  have h := (hg e).preimage_isClosed_of_isClosed isClosed_Icc hK
  exact ((isCompact_Icc.of_isClosed_subset h inter_subset_left).image_of_continuousOn
    ((hc e).mono inter_subset_left)).isClosed

end HeunSpectralTrees.Planar
