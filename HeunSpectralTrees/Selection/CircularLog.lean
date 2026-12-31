module

public import HeunSpectralTrees.Selection.ZeroMeasures
public import HeunSpectralTrees.Selection.Convolution
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith

/-!
# Circle means of logarithmic potentials

A compact support bound and the scalar circle mean formula give absolute
integrability on the product of the angular interval and the measure space,
including circles passing through atoms.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Real

namespace HeunSpectralTrees.Selection

def clippedLog (r : ℝ) (z : ℂ) : ℝ := log (max r ‖z‖)

theorem continuous_clippedLog {r : ℝ} (hr : 0 < r) : Continuous (clippedLog r) :=
  (continuous_const.max continuous_norm).log fun _ ↦ (hr.trans_le (le_max_left _ _)).ne'

theorem scalar_circle_mean (x z : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage (fun w ↦ log ‖w-x‖) z r = clippedLog r (z-x) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)), clippedLog,
    ← log_mul hr.ne' (show max 1 (r⁻¹ * ‖z-x‖) ≠ 0 by positivity),
    mul_max_of_nonneg _ _ hr.le, mul_one, mul_inv_cancel_left₀ hr.ne']

private def angles : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

private instance : IsFiniteMeasure angles := by unfold angles; infer_instance

private theorem circle_mean_eq_integral (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    circleAverage f z r = (2*π)⁻¹ * ∫ θ, f (circleMap z r θ) ∂angles := by
  rw [circleAverage_def, intervalIntegral.integral_of_le (by positivity), smul_eq_mul]
  rfl

private theorem log_circle_integrable (x z : ℂ) (r : ℝ) :
    Integrable (fun θ ↦ log ‖circleMap z r θ - x‖) angles := by
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2*π)).mp
    (circleIntegrable_log_norm_sub_const (a := x) (c := z) r)

private theorem circle_log_integral_lower (x z : ℂ) {r : ℝ} (hr : 0 < r) :
    2*π*log r ≤ ∫ θ, log ‖circleMap z r θ - x‖ ∂angles := by
  have h := scalar_circle_mean x z hr
  rw [circle_mean_eq_integral, inv_mul_eq_iff_eq_mul₀ (by positivity : (2:ℝ)*π ≠ 0)] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (log_le_log hr (le_max_left _ _)) (by positivity)

variable {μ ν : ProbabilityMeasure ℂ} {R r : ℝ}

private theorem integrable_circle_product (z : ℂ) (hr : 0 < r)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0) :
    Integrable (fun p : ℝ × ℂ ↦ log ‖circleMap z r p.1 - p.2‖)
      (angles.prod (μ : Measure ℂ)) := by
  have hm : Measurable (fun p : ℝ × ℂ ↦ log ‖circleMap z r p.1 - p.2‖) := by
    have := (continuous_circleMap z r).measurable
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨.of_forall fun x ↦ log_circle_integrable x z r, ?_⟩
  let C := r + (‖z‖ + |R|)
  refine Integrable.mono' (integrable_const
    ((∫ _θ : ℝ, 2*C ∂angles) - 2*π*log r)) hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
  have hs : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 R := hμ
  filter_upwards [hs] with x hx
  rw [mem_closedBall, dist_zero_right] at hx
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  refine le_trans ?_ (sub_le_sub_left (circle_log_integral_lower x z hr) _)
  have hi := log_circle_integrable x z r
  rw [← integral_sub (integrable_const (2*C)) hi]
  refine integral_mono hi.norm ((integrable_const _).sub hi) fun θ ↦ ?_
  have hu : log ‖circleMap z r θ - x‖ ≤ C := by
    refine (log_le_self (norm_nonneg _)).trans ((norm_circleMap_sub_le z r θ x).trans ?_)
    rw [abs_of_pos hr, dist_eq_norm]
    exact add_le_add_right ((norm_sub_le z x).trans
      (add_le_add le_rfl (hx.trans (le_abs_self R)))) _
  have hc : 0 ≤ C := by unfold C; positivity
  simp only [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem circle_mean_logKernel (z : ℂ) (hr : 0 < r)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0) :
    circleAverage (logKernel μ) z r = average μ (clippedLog r) z := by
  have hi := integrable_circle_product z hr hμ
  rw [circle_mean_eq_integral]
  unfold logKernel average
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x ↦ (circle_mean_eq_integral (fun w ↦ log ‖w-x‖) z r).symm.trans
    (scalar_circle_mean x z hr)

theorem ae_circle_mean_congr {f g : ℂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[volume] g) (r : ℝ) :
    (fun z ↦ circleAverage f z r) =ᵐ[volume] fun z ↦ circleAverage g z r := by
  have hc : Measurable (fun p : ℂ × ℝ ↦ circleMap p.1 r p.2) := by
    have hh : (fun p : ℂ × ℝ ↦ circleMap p.1 r p.2) =
        fun p ↦ p.1 + circleMap 0 r p.2 := by ext; simp [circleMap]
    rw [hh]
    exact measurable_fst.add ((continuous_circleMap 0 r).measurable.comp measurable_snd)
  have ha : ∀ᵐ z : ℂ ∂volume, ∀ᵐ θ ∂angles, f (circleMap z r θ) = g (circleMap z r θ) := by
    apply (Measure.ae_ae_comm (p := fun z θ ↦ f (circleMap z r θ) = g (circleMap z r θ))
      (measurableSet_eq_fun (hf.comp hc) (hg.comp hc))).mpr
    refine .of_forall fun θ ↦ ?_
    have h := (measurePreserving_add_right (volume : Measure ℂ) (circleMap 0 r θ)).quasiMeasurePreserving.ae_eq_comp he
    simpa only [Filter.EventuallyEq, Function.comp_def, circleMap, zero_add] using h
  filter_upwards [ha] with z hz
  rw [circle_mean_eq_integral, circle_mean_eq_integral, integral_congr_ae hz]

theorem ae_average_clippedLog_eq (hr : 0 < r)
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hν : (ν : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (h : logKernel μ =ᵐ[volume] logKernel ν) :
    average μ (clippedLog r) =ᵐ[volume] average ν (clippedLog r) := by
  have hm (σ : ProbabilityMeasure ℂ) : Measurable (logKernel σ) :=
    measurable_average σ (f := fun z ↦ log ‖z‖) (by fun_prop)
  filter_upwards [ae_circle_mean_congr (hm μ) (hm ν) h r] with z hz
  rwa [← circle_mean_logKernel z hr hμ, ← circle_mean_logKernel z hr hν]

end HeunSpectralTrees.Selection
