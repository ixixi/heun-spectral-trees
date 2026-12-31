module

public import HeunSpectralTrees.Selection.ChartNull
public import HeunSpectralTrees.Selection.Convolution
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Integrating the translated kernels in a regular chart
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Pointwise

namespace HeunSpectralTrees.Selection

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜]
    {w : ℂ → ℂ} {K : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem chart_translated_integrable (hm : Measurable w) (hk : IsCompact K)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    {f : ℂ → 𝕜} (hf : Measurable f) (hi : LocallyIntegrable f volume) :
    Integrable (fun p : ℂ × ℂ ↦ f (w p.1 - p.2))
      ((volume.restrict K).prod (μ : Measure ℂ)) := by
  let S := (fun p : ℂ × ℂ ↦ p.1 - p.2) '' ((w '' K) ×ˢ (μ : Measure ℂ).support)
  have hw' : ContinuousOn w K := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have hS : IsCompact S := ((hk.image_of_continuousOn hw').prod hs).image (by fun_prop)
  let g := S.indicator f
  have hg : Measurable g := hf.indicator hS.measurableSet
  have hgi : Integrable g volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (hi.integrableOn_isCompact hS)
  have h₁ := integrable_translated μ hg hgi
  have h₂ : Integrable (fun p : ℂ × ℂ ↦ g (w p.1 - p.2))
      ((volume.restrict K).prod (μ : Measure ℂ)) := by
    refine (integrable_prod_iff ((hg.comp ((hm.comp measurable_fst).sub
      measurable_snd)).aestronglyMeasurable)).mpr ⟨?_,?_⟩
    · exact ae_chart_pullback hm hk.measurableSet hw hinj hd h₁.prod_right_ae
    · exact integrableOn_pullback hk hw hinj hd
        (h₁.integral_norm_prod_left.integrableOn (s := w '' K))
  refine h₂.congr ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hg.comp ((hm.comp measurable_fst).sub measurable_snd))
    (hf.comp ((hm.comp measurable_fst).sub measurable_snd)))).mpr ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
  have hs' : w z-x ∈ S := ⟨(w z,x),⟨Set.mem_image_of_mem w hz,hx⟩,rfl⟩
  exact Set.indicator_of_mem hs' f

end HeunSpectralTrees.Selection
