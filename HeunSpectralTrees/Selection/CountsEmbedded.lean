module

public import HeunSpectralTrees.Selection.CountsJoin

/-!
# Local injectivity across the join and at both ends
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

variable {B : Marked k → ℝ → ℂ}

theorem continued_injective (ha : MotionTo p γ s A)
    (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2)
    (hb : ∀ᶠ q in 𝓝 p, InjOn (B q) (Ici s)) :
    (∀ t ∈ Ici (0 : ℝ), ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 (p,t,t),
      0 ≤ q.2.1 → 0 ≤ q.2.2 → continued s A B q.1 q.2.1 = continued s A B q.1 q.2.2 →
        q.2.1 = q.2.2) ∧
    ∀ᶠ q : Marked k × ℝ × ℝ in 𝓝 p ×ˢ (atTop ×ˢ atTop),
      continued s A B q.1 q.2.1 = continued s A B q.1 q.2.2 → q.2.1 = q.2.2 := by
  have hi : ∀ᶠ q in 𝓝 p, InjOn (continued s A B q) (Ici s) := by
    filter_upwards [continued_late hj,hb] with q hq hq'
    exact fun t ht u hu he ↦ hq' ht hu ((hq ht).symm.trans (he.trans (hq hu)))
  constructor
  · intro t ht
    rcases le_or_gt t s with h|h
    · have hq := continued_early hj h
      have h₁ := ((continuous_fst.prodMk continuous_snd.fst).tendsto (p,t,t)).eventually hq
      have h₂ := ((continuous_fst.prodMk continuous_snd.snd).tendsto (p,t,t)).eventually hq
      filter_upwards [h₁,h₂,ha.local_inj t ⟨ht,h⟩] with q hx hy hq' hx' hy' he
      exact hq' hx' hy' (hx.symm.trans (he.trans hy))
    filter_upwards [(continuous_fst.tendsto (p,t,t)).eventually hi,
      (continuous_snd.fst.tendsto (p,t,t)).eventually (lt_mem_nhds h),
      (continuous_snd.snd.tendsto (p,t,t)).eventually (lt_mem_nhds h)]
      with q hq hs ht' _ _ hq'
    exact hq (le_of_lt hs) (le_of_lt ht') hq'
  refine eventually_prod_iff.mpr ⟨_,hi,Ici s ×ˢ Ici s,
    prod_mem_prod (Ici_mem_atTop _) (Ici_mem_atTop _),?_⟩
  intro q hq u hu
  exact fun he ↦ hq hu.1 hu.2 he

theorem continued_embedded (ha : MotionTo p γ s A)
    (hj : ∀ᶠ u : Marked k × ℝ in 𝓝 (p,s), B u.1 u.2 = A u.1 u.2)
    (hb : ∀ t ≥ s, ContinuousAt (Function.uncurry B) (p,t))
    (hi : ∀ᶠ q in 𝓝 p, ContinuousOn (B q) (Ici s) ∧ InjOn (B q) (Ici s))
    (h₀ : ∀ t ≥ s, B p t = γ t)
    (ht : Tendsto (fun q : Marked k × ℝ ↦ B q.1 q.2 / (Real.exp q.2 : ℂ))
      (𝓝 p ×ˢ atTop) (𝓝 (terminalCoefficient γ)))
    {b : Marked k → ℂ}
    (hc : ∀ᶠ q in 𝓝 p, Tendsto (fun t ↦ B q t / (Real.exp t:ℂ)) atTop (𝓝 (b q)))
    (hd : Tendsto b (𝓝 p) (𝓝 (terminalCoefficient γ))) :
    RayMotion (continued s A B) p γ b ∧ WidthClosure.EmbeddedBranch p γ (continued s A B) ∧
      ∀ᶠ q in 𝓝 p, continued s A B q 0 = q.2 := by
  have hbase : continued s A B p = γ := by
    funext u
    unfold continued
    split
    next h => exact ha.base u h
    next h => exact h₀ u (not_le.mp h).le
  have hcont := continued_continuous ha hj hb
  have hedge := continued_edge ha hj (hi.mono fun _ h ↦ h.1)
  obtain ⟨hl,hf⟩ := continued_injective ha hj (hi.mono fun _ h ↦ h.2)
  have ht' : Tendsto (fun q : Marked k × ℝ ↦ continued s A B q.1 q.2 / (Real.exp q.2 : ℂ))
      (𝓝 p ×ˢ atTop) (𝓝 (terminalCoefficient γ)) := by
    apply ht.congr'
    filter_upwards [tendsto_snd.eventually (eventually_gt_atTop s)] with q hq
    rw [continued,ite_eq_right (not_le.mpr hq)]
  refine ⟨⟨hbase,hcont,?_,ht',?_,hd⟩,⟨hbase,hcont,hl,hf,ht'⟩,?_⟩
  · filter_upwards [hedge] with q hq
    exact ⟨hq.1,fun t ht ↦ (hq.2 t ht).trans (hq.2 0 le_rfl).symm⟩
  · filter_upwards [hc] with q hq
    apply hq.congr'
    filter_upwards [eventually_gt_atTop s] with u hu
    rw [continued,ite_eq_right (not_le.mpr hu)]
  exact hedge.mono fun _ h ↦ h.2 0 le_rfl

end HeunSpectralTrees.Selection
