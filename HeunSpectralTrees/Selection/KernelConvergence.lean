module

public import HeunSpectralTrees.Selection.Convolution
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Local L¹ convergence for singular kernels
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace HeunSpectralTrees.Selection

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [SecondCountableTopology 𝕜]
    {μ : ProbabilityMeasure ℂ} {μs : ℕ → ProbabilityMeasure ℂ}

theorem tendsto_eLpNorm_average {f : ℂ → 𝕜}
    (hw : Tendsto μs atTop (𝓝 μ)) (hfm : Measurable f) (hf : Integrable f volume)
    {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ν ≤ volume) :
    Tendsto (fun i ↦ eLpNorm (average (μs i) f - average μ f) 1 ν) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hδ := ENNReal.half_pos hε.ne'
  have hδ' := ENNReal.half_pos hδ.ne'
  obtain ⟨g,hgc,hg,hgm,hgi⟩ := hf.exists_hasCompactSupport_lintegral_sub_le hδ'.ne'
  let G : CompactlySupportedContinuousMap ℂ 𝕜 := ⟨⟨g,hgm⟩,hgc⟩
  have hlim : Tendsto (fun i ↦ eLpNorm (average (μs i) g - average μ g) 1 ν)
      atTop (𝓝 0) := tendsto_eLpNorm_average_bounded hw G.toBoundedContinuousFunction ν
  have hsub (σ : ProbabilityMeasure ℂ) :
      eLpNorm (average σ f - average σ g) 1 ν ≤ ε/2/2 :=
    (eLpNorm_average_sub_le σ hν hfm hf hgm.measurable hgi).trans hg
  filter_upwards [hlim.eventually_le_const hδ] with i hi
  have heq : average (μs i) f - average μ f =
      (average (μs i) f - average (μs i) g + (average μ g - average μ f)) +
        (average (μs i) g - average μ g) := by abel
  rw [heq]
  refine (eLpNorm_add_le le_rfl).trans ?_
  have hsub' : eLpNorm (average μ g - average μ f) 1 ν ≤ ε/2/2 := by
    rw [eLpNorm_sub_comm]
    exact hsub μ
  refine le_trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add (hsub (μs i)) hsub')) hi) ?_
  rw [ENNReal.add_halves, ENNReal.add_halves]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] in
theorem average_eq_indicator {R : ℝ} (f : ℂ → 𝕜)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0) (r : ℝ) :
    average μ ((closedBall 0 (r+R)).indicator f) =ᵐ[volume.restrict (closedBall (0 : ℂ) r)]
      average μ f := by
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  apply integral_congr_ae
  have hx : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 R := hμ
  filter_upwards [hx] with x hx
  refine Set.indicator_of_mem ?_ _
  rw [mem_closedBall, dist_zero_right] at hz hx ⊢
  exact (norm_sub_le _ _).trans (add_le_add hz hx)

theorem tendsto_eLpNorm_average_local {f : ℂ → 𝕜} {R : ℝ}
    (hw : Tendsto μs atTop (𝓝 μ)) (hfm : Measurable f) (hf : LocallyIntegrable f volume)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hμs : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 R)ᶜ = 0) (r : ℝ) :
    Tendsto (fun i ↦ eLpNorm (average (μs i) f - average μ f) 1
      (volume.restrict (closedBall (0 : ℂ) r))) atTop (𝓝 0) := by
  let ν := volume.restrict (closedBall (0 : ℂ) r)
  have : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    exact ((isCompact_closedBall (0 : ℂ) r).measure_lt_top (μ := volume)).ne
  have hfi := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.integrableOn_isCompact (isCompact_closedBall 0 (r+R)))
  refine (tendsto_eLpNorm_average hw (hfm.indicator measurableSet_closedBall)
    hfi (ν := ν) Measure.restrict_le_self).congr' ?_
  filter_upwards [hμs] with i hi
  exact eLpNorm_congr_ae ((average_eq_indicator f hi r).sub (average_eq_indicator f hμ r))

theorem tendstoInMeasure_average_local {f : ℂ → 𝕜} {R : ℝ}
    (hw : Tendsto μs atTop (𝓝 μ)) (hfm : Measurable f) (hf : LocallyIntegrable f volume)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hμs : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 R)ᶜ = 0) (r : ℝ) :
    TendstoInMeasure (volume.restrict (closedBall (0 : ℂ) r))
      (fun i ↦ average (μs i) f) atTop (average μ f) :=
  tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_eLpNorm_average_local hw hfm hf hμ hμs r)

end HeunSpectralTrees.Selection
