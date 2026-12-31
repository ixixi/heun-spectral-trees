module

public import HeunSpectralTrees.Selection.JointActions

/-!
# Local chambers labelled by one maximizing branch
-/

@[expose] public section

open Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] [Fintype ι]
    {A : E → ι → ℂ} {p : E} {D : Set E}

omit [Fintype ι] [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem winner_convex (i : ι) : Convex ℝ {q : E × (ι → ℂ) | wins i q.2} := by
  intro u hu v hv a b ha hb hab j hj
  have hh : (a * (u.2 j).re + b * (v.2 j).re) < a * (u.2 i).re + b * (v.2 i).re := by
    rcases ha.eq_or_lt with e|h
    · have h : 0 < b := by rw [← e,zero_add] at hab; exact hab.symm ▸ zero_lt_one
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hu j hj).le ha)
        (mul_lt_mul_of_pos_left (hv j hj) h)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu j hj) h)
        (mul_le_mul_of_nonneg_left (hv j hj).le hb)
  change ((a • u.2 + b • v.2) j).re < ((a • u.2 + b • v.2) i).re
  simpa only [Pi.add_apply,Pi.smul_apply,Complex.add_re,
    Complex.smul_re,smul_eq_mul] using hh

theorem winner_closure (ha : AnalyticAt ℂ A p)
    (hs : Function.Surjective (fderiv ℂ A p))
    (he : ∀ i j, (A p i).re = (A p j).re) (i : ι) :
    p ∈ closure {x | wins i (A x)} := by
  classical
  obtain ⟨G,h₀,hg,_,hr⟩ := analytic_fibre_section ha hs
  let u : ι → ℂ := fun j ↦ if j = i then 1 else 0
  let f : ℝ → E × (ι → ℂ) := fun t ↦ (p,A p + t • u)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (p,A p)) := by
    have hc : Continuous f := by unfold f; fun_prop
    have hh := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    simpa only [show f 0 = (p,A p) by simp [f]] using hh
  have h := hg.continuousAt.tendsto.comp ht
  rw [h₀] at h
  apply mem_closure_of_tendsto h
  filter_upwards [ht.eventually hr,self_mem_nhdsWithin] with t he' ht'
  change wins i (A (G (f t)))
  rw [he']
  intro j hj
  simpa [f,u,hj,Complex.real_smul,he j i] using (show (0:ℝ) < t from ht')

theorem winner_chamber (ha : AnalyticAt ℂ A p)
    (hs : Function.Surjective (fderiv ℂ A p))
    (hd : ∀ᶠ y in 𝓝 p, y ∈ D ↔ strictWinner (A y)) (i : ι) :
    ∃ S ⊆ D, IsPreconnected S ∧ ∀ᶠ x in 𝓝 p, wins i (A x) → x ∈ S := by
  obtain ⟨G,h₀,hg,hl,hr⟩ := analytic_fibre_section ha hs
  have ht := hg.continuousAt.tendsto
  rw [h₀] at ht
  obtain ⟨r,hr₀,hb⟩ := eventually_nhds_iff_ball.mp
    (hg.eventually_analyticAt.and (hr.and (ht.eventually hd)))
  let V := ball (p,A p) r ∩ {q : E × (ι → ℂ) | wins i q.2}
  have hc : Convex ℝ V := (convex_ball _ _).inter (winner_convex i)
  have hg' : ContinuousOn G V := fun x hx ↦ (hb _ hx.1).1.continuousAt.continuousWithinAt
  refine ⟨G '' V,?_,hc.isPreconnected.image G hg',?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨_,h₁,h₂⟩ := hb _ hq.1
    rw [h₂,h₁]
    exact ⟨i,hq.2⟩
  · have hv : ∀ᶠ x in 𝓝 p, (x,A x) ∈ ball (p,A p) r :=
      (continuousAt_id.prodMk_nhds ha.continuousAt).eventually (ball_mem_nhds _ hr₀)
    filter_upwards [hv,hl] with x hx he hwin
    exact ⟨_,⟨hx,hwin⟩,he⟩

end HeunSpectralTrees.Selection
