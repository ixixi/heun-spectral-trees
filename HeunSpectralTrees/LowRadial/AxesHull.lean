module

public import HeunSpectralTrees.LowRadial.SymmetricTrace

@[expose] public section

/-! # Exclusion of an interior contact with a supporting circle -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

variable {k : ℕ} {ℓ : Fin (k+1) → ℝ}
    {γ : Fin (k+1) → ℝ → ℂ} {X : Fin (k+1) → ℂ}

structure AxisTraces (ℓ : Fin (k+1) → ℝ) (γ : Fin (k+1) → ℝ → ℂ) : Prop where
  positive : ∀ j, 0 < ℓ j
  continuous : ∀ j, ContinuousOn (γ j) (Icc 0 1)
  faces : ∀ j, ∀ t ∈ Ioo (0:ℝ) 1, ∃ T C U V,
    WedgeTrace T C (axisField ℓ γ) (γ j) t U ∧
    WedgeTrace (conj T) C (axisField ℓ γ) (γ j) t V

theorem axes_subset (h : AxisTraces ℓ γ)
    (ho : ∀ j, γ j 0 = 0) (hx : ∀ j, γ j 1 = X j)
    (hapex : ∀ n : ℂ, n ≠ 0 → ∃ q ∈ axisUnion γ, 0 < ⟪n,q⟫) :
    axisUnion γ ⊆ convexHull ℝ (range X) := by
  by_contra h'
  obtain ⟨c,p,hc,hp,hn,hq,hm⟩ := circle_contact h.continuous hapex h'
  have hi (j) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (he : γ j s = p) : s ∈ Ioo (0:ℝ) 1 := by
    refine ⟨hs.1.lt_of_ne (fun e => hp ?_),hs.2.lt_of_ne (fun e => hn j ?_)⟩
    · rw [← he,← e,ho]
    · rw [← he,e,hx]
  have hd := sub_ne_zero.mpr hc.symm
  obtain ⟨R,hR,hr⟩ := field_limit h.positive h.continuous hd
    (fun j => (ho j).trans_ne hp.symm) hm (by
      intro j s hs he
      obtain ⟨_,_,_,_,a,_⟩ := h.faces j s (hi j s hs he)
      exact ⟨hi j s hs he,a.smooth.1,a.smooth.2.2⟩)
  obtain ⟨j,t,ht,he⟩ := mem_iUnion.mp hq
  obtain ⟨_,_,_,_,a,b⟩ := h.faces j t (hi j t ht he)
  have ht' := hi j t ht he
  subst p
  have hv := support_tangent ht' a.smooth.1.differentiableAt
    (fun s hs => hm _ (mem_axisUnion γ j hs))
  exact hR.ne (tendsto_nhds_unique (symmetric_trace a b ht' hd hv) hr)

theorem positive_tips_of_axes (h : axisUnion γ ⊆ convexHull ℝ (range X))
    (hapex : ∀ n : ℂ, n ≠ 0 → ∃ q ∈ axisUnion γ, 0 < ⟪n,q⟫) :
    PositiveTips X := by
  intro n hn
  by_contra! hp
  have hl : IsLinearMap ℝ (fun z : ℂ => ⟪n,z⟫) :=
    ⟨fun _ _ => inner_add_right _ _ _,fun _ _ => real_inner_smul_right _ _ _⟩
  have hsub : convexHull ℝ (range X) ⊆ {z | ⟪n,z⟫ ≤ 0} :=
    convexHull_min (range_subset_iff.mpr hp) (convex_halfSpace_le hl _)
  obtain ⟨q,hq,hq'⟩ := hapex n hn
  exact hq'.not_ge (hsub (h hq))

end
end HeunSpectralTrees.LowRadial
