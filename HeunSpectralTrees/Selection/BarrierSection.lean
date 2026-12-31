module

public import HeunSpectralTrees.Geometry.Vertical

/-!
# Holomorphic projection onto nearby fibres of a submersion

The auxiliary variable avoids choosing coordinates on the kernel.
-/

@[expose] public noncomputable section

open Filter Topology

namespace HeunSpectralTrees.Selection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace E] [CompleteSpace F]
    {A : E → F} {p : E}

theorem analytic_fibre_section (ha : AnalyticAt ℂ A p)
    (hs : Function.Surjective (fderiv ℂ A p)) :
    ∃ G : E × F → E, G (p,A p) = p ∧ AnalyticAt ℂ G (p,A p) ∧
      (∀ᶠ x in 𝓝 p, G (x,A x) = x) ∧ ∀ᶠ q in 𝓝 (p,A p), A (G q) = q.2 := by
  obtain ⟨B,hB⟩ := (fderiv ℂ A p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let L := (ContinuousLinearMap.fst ℂ E F) - B.comp (ContinuousLinearMap.snd ℂ E F)
  let T : E × F → E × F := fun q ↦ (L q,A q.1)
  let D := L.prod ((fderiv ℂ A p).comp (ContinuousLinearMap.fst ℂ E F))
  have ht : AnalyticAt ℂ T (p,0) := (L.analyticAt _).prod
    (ha.comp (f := Prod.fst) ((ContinuousLinearMap.fst ℂ E F).analyticAt _))
  have hd : HasFDerivAt T D (p,0) := L.hasFDerivAt.prodMk
    (ha.differentiableAt.hasFDerivAt.comp _ (hasFDerivAt_fst (𝕜 := ℂ)))
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D.toLinearMap).mpr
    rintro ⟨x,y⟩ he
    change (x - B y,fderiv ℂ A p x) = (0,0) at he
    have hx := sub_eq_zero.mp (congrArg Prod.fst he)
    have hy : fderiv ℂ A p x = 0 := congrArg Prod.snd he
    change x = B y at hx
    rw [hx,← ContinuousLinearMap.comp_apply,hB,ContinuousLinearMap.id_apply] at hy
    rw [hx,hy,map_zero]
    rfl
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) rfl).mp hi
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hb⟩).toContinuousLinearEquiv
  have hd' : HasStrictFDerivAt T e.toContinuousLinearMap (p,0) := by
    have h := ht.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  let R := hd'.toOpenPartialHomeomorph T
  have hp : (p,0) ∈ R.source := hd'.mem_toOpenPartialHomeomorph_source
  have hR : AnalyticAt ℂ R.symm (T (p,0)) :=
    R.analyticAt_symm' (i := e) hp ht hd.fderiv
  have h₀ (x : E) : T (x,0) = (x,A x) := by simp [T,L]
  rw [← h₀]
  refine ⟨Prod.fst ∘ R.symm,congrArg Prod.fst (R.left_inv hp),
    (ContinuousLinearMap.fst ℂ E F).analyticAt _ |>.comp hR,?_,?_⟩
  · have hc : ContinuousAt (fun x : E ↦ (x,(0:F))) p :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc.eventually (R.open_source.mem_nhds hp)] with x hx
    rw [← h₀]
    exact congrArg Prod.fst (R.left_inv hx)
  · filter_upwards [R.open_target.mem_nhds (R.map_source hp)] with q hq
    exact congrArg Prod.snd (R.right_inv hq)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [CompleteSpace E] [CompleteSpace F] in
theorem fibre_injective {G : E × F → E} (ha : AnalyticAt ℂ A p)
    (hg : AnalyticAt ℂ G (p,A p)) (hl : ∀ᶠ x in 𝓝 p, G (x,A x) = x)
    (hc : ∀ᶠ x in 𝓝 p, G (x,A p) = p) :
    Function.Injective (fderiv ℂ A p) := by
  apply (injective_iff_map_eq_zero (fderiv ℂ A p).toLinearMap).mpr
  intro v hv
  change fderiv ℂ A p v = 0 at hv
  let g := fderiv ℂ G (p,A p)
  have hd : HasFDerivAt G g (p,A p) := hg.differentiableAt.hasFDerivAt
  have hx := hasFDerivAt_id (𝕜 := ℂ) p
  have h₁ := hd.comp (f := fun x ↦ (x,A x)) p (hx.prodMk ha.differentiableAt.hasFDerivAt)
  have h₂ := hd.comp (f := fun x ↦ (x,A p)) p (hx.prodMk (hasFDerivAt_const (A p) p))
  have h₃ : g (v,fderiv ℂ A p v) = v := DFunLike.congr_fun
    ((h₁.congr_of_eventuallyEq (Filter.EventuallyEq.symm hl)).unique hx) v
  have h₄ : g (v,0) = 0 := DFunLike.congr_fun
    ((h₂.congr_of_eventuallyEq (Filter.EventuallyEq.symm hc)).unique (hasFDerivAt_const p p)) v
  rw [hv,h₄] at h₃
  exact h₃.symm

end HeunSpectralTrees.Selection
