module

public import HeunSpectralTrees.Selection.ChartAverage

/-!
# Test integrals of compactly supported averages in a chart
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HeunSpectralTrees.Selection

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {K : Set ℂ} {μ : ProbabilityMeasure ℂ}
    {G : ℂ → ℂ → 𝕜} {q : ℂ → 𝕜}

theorem chart_weight_integrable (hk : IsCompact K)
    (hi : Integrable (Function.uncurry G) ((volume.restrict K).prod (μ : Measure ℂ)))
    (hq : ContinuousOn q K) (hs : Function.support q ⊆ K) :
    Integrable (fun p : ℂ × ℂ ↦ q p.1 * G p.1 p.2) (volume.prod (μ : Measure ℂ)) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hq
  have hm := (hq.aestronglyMeasurable (μ := volume) hk.measurableSet).aemeasurable
  have him : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ q p.1)
      ((volume.restrict K).prod (μ : Measure ℂ)) := hm.comp_fst.aestronglyMeasurable
  have hj := hi.bdd_mul him (Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem hk.measurableSet).mono hC))
  rw [Measure.restrict_prod_eq_prod_univ] at hj
  refine (integrableOn_iff_integrable_of_support_subset (s := K ×ˢ Set.univ) ?_).mp hj
  exact fun p hp ↦ ⟨hs (left_ne_zero_of_mul hp),Set.mem_univ _⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
theorem chart_fubini (h : Integrable (Function.uncurry G)
    (volume.prod (μ : Measure ℂ))) :
    Integrable (fun z ↦ ∫ x, G z x ∂(μ : Measure ℂ)) volume ∧
    Integrable (fun x ↦ ∫ z, G z x) (μ : Measure ℂ) ∧
    (∫ z, ∫ x, G z x ∂(μ : Measure ℂ)) = (∫ x, ∫ z, G z x ∂(volume : Measure ℂ) ∂(μ : Measure ℂ)) :=
  ⟨h.integral_prod_left,h.integral_prod_right,integral_integral_swap h⟩

end HeunSpectralTrees.Selection

namespace HeunSpectralTrees.Selection

open MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜] {w : ℂ → ℂ} {K : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem chart_weight_fubini (hm : Measurable w) (hk : IsCompact K)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    {f : ℂ → 𝕜} (hf : Measurable f) (hi : LocallyIntegrable f volume)
    {q : ℂ → 𝕜} (hq : ContinuousOn q K) (hqs : Function.support q ⊆ K) :
    Integrable (fun z ↦ q z * average μ f (w z)) volume ∧
    Integrable (fun x ↦ ∫ z, q z * f (w z - x)) (μ : Measure ℂ) ∧
    (∫ z, q z * average μ f (w z)) =
      ∫ x, (∫ z, q z * f (w z - x)) ∂(μ : Measure ℂ) := by
  have ht := chart_translated_integrable hm hk hw hinj hd hs hf hi
  have hi' := chart_weight_integrable (G := fun z x ↦ f (w z - x)) hk ht hq hqs
  have h := chart_fubini (G := fun z x ↦ q z * f (w z - x)) (μ := μ) hi'
  simpa only [average,integral_const_mul] using h

end HeunSpectralTrees.Selection
