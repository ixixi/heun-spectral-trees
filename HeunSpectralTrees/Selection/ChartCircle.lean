module

public import HeunSpectralTrees.Selection.CircularLog
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Circle means of a continuous representative at every center
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Real Set

namespace HeunSpectralTrees.Selection

private theorem continuous_integral_center {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {K : Set X} (hK : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    {f : ℂ → X → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z ↦ ∫ x, f z x ∂ν) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod hK).exists_bound_of_continuousOn
    hf.continuousOn
  apply tendsto_integral_filter_of_norm_le_const (F := f)
  · exact .of_forall fun w ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine ⟨C,?_⟩
    filter_upwards [closedBall_mem_nhds z zero_lt_one] with w hw
    filter_upwards [hν] with x hx
    exact hC (w,x) ⟨hw,hx⟩
  · exact .of_forall fun x ↦ (hf.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem continuous_circle_center {V : ℂ → ℝ} (hV : Continuous V) (r : ℝ) :
    Continuous (fun z ↦ circleAverage V z r) := by
  have h : Continuous (Function.uncurry fun z : ℂ ↦ fun θ ↦ V (circleMap z r θ)) := by
    apply hV.comp (f := fun p : ℂ × ℝ ↦ circleMap p.1 r p.2)
    have hh : (fun p : ℂ × ℝ ↦ circleMap p.1 r p.2) =
        fun p ↦ p.1 + circleMap 0 r p.2 := by ext; simp [circleMap]
    rw [hh]
    exact continuous_fst.add ((continuous_circleMap 0 r).comp continuous_snd)
  simp_rw [circleAverage_def, intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  exact (continuous_const (y := (2*π)⁻¹)).smul (continuous_integral_center (ν := volume.restrict (Ioc 0 (2*π))) (K := Icc 0 (2*π)) isCompact_Icc
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hθ ↦ Ioc_subset_Icc_self hθ) h)

variable {μ : ProbabilityMeasure ℂ} {V : ℂ → ℝ}

theorem circle_center_logKernel (hμ : IsCompact (μ : Measure ℂ).support)
    (hV : Continuous V) (he : logKernel μ =ᵐ[volume] V)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    average μ (clippedLog r) z = circleAverage V z r := by
  obtain ⟨R,hR⟩ := hμ.exists_bound_of_continuousOn continuous_id.continuousOn
  have hs : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
    change ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 R
    filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
    rw [mem_closedBall,dist_zero_right]
    exact hR x hx
  have hc : Continuous (average μ (clippedLog r)) :=
    continuous_integral_center hμ (μ : Measure ℂ).support_mem_ae
      ((continuous_clippedLog hr).comp (continuous_fst.sub continuous_snd))
  have ha : average μ (clippedLog r) =ᵐ[volume] (fun z ↦ circleAverage V z r) := by
    have hm : Measurable (logKernel μ) :=
      measurable_average μ (f := fun z ↦ log ‖z‖) (by fun_prop)
    filter_upwards [ae_circle_mean_congr hm hV.measurable he r] with w hw
    rwa [← circle_mean_logKernel w hr hs]
  exact congrFun (Measure.eq_of_ae_eq ha hc (continuous_circle_center hV r)) z

end HeunSpectralTrees.Selection
