module

public import HeunSpectralTrees.Periods.Cauchy
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Differentiating a logarithmic potential on the complement

The derivative here is a real continuous linear map on the complex plane.
The proof only chooses logarithms near the normalized value one.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Metric
open scoped Topology

def realPartProduct : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

theorem hasFDerivAt_log_distance {z x : ℂ} (hx : z - x ≠ 0) :
    HasFDerivAt (fun w : ℂ => Real.log ‖w - x‖) (realPartProduct (1 / (z - x))) z := by
  have hd := (((hasDerivAt_id' z).sub_const x).div_const (z - x)).clog
    (by simpa only [div_self hx] using Complex.one_mem_slitPlane)
  rw [div_self hx, div_one] at hd
  have hr := Complex.reCLM.hasFDerivAt.comp z hd.complexToReal_fderiv
  have hr' : HasFDerivAt (fun w => (Complex.log ((w - x) / (z - x))).re)
      (realPartProduct (1 / (z - x))) z := hr
  apply (hr'.add_const (Real.log ‖z - x‖)).congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_ne hx] with w hw
  change w - x ≠ 0 at hw
  simp only [Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hx), sub_add_cancel]

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem log_distance_integrable (hμ : IsCompact μ.support) {z : ℂ} (hz : z ∉ μ.support) :
    Integrable (fun x : ℂ => Real.log ‖z - x‖) μ := by
  have hc : ContinuousOn (fun x : ℂ => Real.log ‖z - x‖) μ.support :=
    (continuous_const.sub continuous_id).norm.continuousOn.log
      fun x hx => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by change z ≠ x; rintro rfl; exact hz hx))
  have hi := hc.integrableOn_compact (μ := μ) hμ
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := μ.support) Measure.support_mem_ae] at hi

theorem potential_derivative (hμ : IsCompact μ.support) {z : ℂ} (hz : z ∉ μ.support) :
    HasFDerivAt (fun w : ℂ => ∫ x, Real.log ‖w - x‖ ∂μ)
      (realPartProduct (∫ x, 1 / (z - x) ∂μ)) z := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp (μ.isOpen_compl_support.mem_nhds hz)
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hd (x : ℂ) (hx : x ∈ μ.support) (w : ℂ) (hw : w ∈ ball z r) :
      r ≤ ‖w - x‖ := by
    have hv : ε ≤ dist x z := le_of_not_gt fun h => hs (mem_ball.mpr h) hx
    have ht := dist_triangle x w z
    rw [dist_comm x w, dist_eq_norm w x] at ht
    rw [mem_ball] at hw
    dsimp [r] at *
    linarith
  let F := fun w x : ℂ => Real.log ‖w - x‖
  let d := fun w x : ℂ => realPartProduct (1 / (w - x))
  have hm (w : ℂ) : AEStronglyMeasurable (F w) μ :=
    (measurable_const.sub measurable_id).norm.log.aestronglyMeasurable
  have hi : Integrable (fun x => 1 / (z - x)) μ := by
    refine (integrable_const (r⁻¹)).mono'
      (measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [one_div, norm_inv]
    exact inv_anti₀ hr (hd x hx z (mem_ball_self hr))
  have hn : AEStronglyMeasurable (d z) μ :=
    realPartProduct.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, ‖d w x‖ ≤ ‖realPartProduct‖ * r⁻¹ := by
    filter_upwards [Measure.support_mem_ae] with x hx
    intro w hw
    refine (realPartProduct.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [one_div, norm_inv]
    exact inv_anti₀ hr (hd x hx w hw)
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ ball z r, HasFDerivAt (fun s => F s x) (d w x) w := by
    filter_upwards [Measure.support_mem_ae] with x hx
    intro w hw
    exact hasFDerivAt_log_distance (norm_pos_iff.mp (hr.trans_le (hd x hx w hw)))
  rw [← realPartProduct.integral_comp_comm hi]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := d) (bound := fun _ => ‖realPartProduct‖ * r⁻¹) (ball_mem_nhds z hr)
    (Eventually.of_forall hm) (log_distance_integrable hμ hz) hn hb (integrable_const _) hdiff

end HeunSpectralTrees.Periods

