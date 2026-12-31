module

public import HeunSpectralTrees.Selection.Compactness
public import Mathlib.Topology.TietzeExtension

/-!
# Test functions which are continuous on a common compact set
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {K : Set ℂ} {f : ℂ → ℝ} {μ : ProbabilityMeasure ℂ} {μs : ℕ → ProbabilityMeasure ℂ}

theorem integral_tendsto_on_compact (hK : IsCompact K) (hf : ContinuousOn f K)
    (hμ : (μ : Measure ℂ) Kᶜ = 0)
    (hμs : ∀ᶠ i in atTop, (μs i : Measure ℂ) Kᶜ = 0)
    (hw : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure ℂ)) atTop (𝓝 (∫ x, f x ∂(μ : Measure ℂ))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F := BoundedContinuousFunction.mkOfCompact
    (⟨K.domRestrict f,continuousOn_iff_continuous_domRestrict.mp hf⟩ : C(K, ℝ))
  obtain ⟨g,_,hg⟩ := F.exists_norm_eq_domRestrict_eq_of_closed hK.isClosed
  have he (ν : ProbabilityMeasure ℂ) (hν : (ν : Measure ℂ) Kᶜ = 0) :
      (∫ x, g x ∂(ν : Measure ℂ)) = ∫ x, f x ∂(ν : Measure ℂ) := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂(ν : Measure ℂ), x ∈ K from ae_iff.mpr hν] with x hx
    exact DFunLike.congr_fun hg ⟨x,hx⟩
  rw [← he μ hμ]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g).congr' ?_
  filter_upwards [hμs] with i hi
  exact he _ hi

end HeunSpectralTrees.Selection
