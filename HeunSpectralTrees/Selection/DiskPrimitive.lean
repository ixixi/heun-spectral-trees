module

public import HeunSpectralTrees.Selection.Outside
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A holomorphic primitive for logarithmic differences on a zero-free disk
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {μ : ProbabilityMeasure ℂ} {r : ℝ} {z x : ℂ}

def diskPrimitive (μ : ProbabilityMeasure ℂ) (z : ℂ) : ℂ :=
  ∫ x, Complex.log (1-z*x) ∂(μ : Measure ℂ)

theorem disk_slit (hz : ‖z‖ < r) (hx : x ∈ closedBall (0 : ℂ) r⁻¹) :
    1-z*x ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg, norm_mul]
  rw [mem_closedBall, dist_zero_right] at hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (by rw [← div_eq_mul_inv]; exact (div_lt_one ((norm_nonneg z).trans_lt hz)).mpr hz)

theorem continuousOn_diskLog (hz : ‖z‖ < r) :
    ContinuousOn (fun x ↦ Complex.log (1-z*x)) (closedBall 0 r⁻¹) :=
  (continuous_const.sub (continuous_const.mul continuous_id')).continuousOn.clog
    fun _ hx ↦ disk_slit hz hx

theorem integrable_diskLog (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hz : ‖z‖ < r) : Integrable (fun x ↦ Complex.log (1-z*x)) (μ : Measure ℂ) := by
  have hi := (continuousOn_diskLog hz).integrableOn_compact
    (μ := (μ : Measure ℂ)) (isCompact_closedBall _ _)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)] at hi

theorem hasDerivAt_diskPrimitive (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hz : ‖z‖ < r) :
    HasDerivAt (diskPrimitive μ) (∫ x, -x/(1-z*x) ∂(μ : Measure ℂ)) z := by
  obtain ⟨b,hb,hbr⟩ := exists_between hz
  have hr := (norm_nonneg z).trans_lt hz
  have hbr' : 0 < 1 - b*r⁻¹ := sub_pos.mpr (by
    rw [← div_eq_mul_inv]; exact (div_lt_one hr).mpr hbr)
  have hx : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 r⁻¹ := ae_iff.mpr hμ
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x : ℂ ↦ Complex.log (1-z*x)) (F' := fun z x ↦ -x/(1-z*x))
    (bound := fun _ ↦ r⁻¹ / (1-b*r⁻¹))
    (isOpen_ball.mem_nhds (show z ∈ ball 0 b by rwa [mem_ball, dist_zero_right]))
    (.of_forall fun _ ↦ by apply Measurable.aestronglyMeasurable; fun_prop)
    (integrable_diskLog hμ hz) (by apply Measurable.aestronglyMeasurable; fun_prop)
    (by
      filter_upwards [hx] with x h
      rw [mem_closedBall, dist_zero_right] at h
      intro w hw
      rw [mem_ball, dist_zero_right] at hw
      rw [norm_div, norm_neg]
      refine div_le_div₀ (inv_pos.mpr hr).le h hbr' ?_
      have ht := norm_sub_norm_le (1 : ℂ) (w*x)
      rw [norm_one, norm_mul] at ht
      exact (sub_le_sub_left (mul_le_mul hw.le h (norm_nonneg _)
        ((norm_nonneg _).trans hw.le)) _).trans ht)
    (integrable_const _)
    (by
      filter_upwards [hx] with x h
      intro w hw
      rw [mem_ball, dist_zero_right] at hw
      simpa only [one_mul] using (((hasDerivAt_id' w).mul_const x).const_sub (1 : ℂ)).clog
        (disk_slit (hw.trans hbr) h))
  exact hd.2

theorem analytic_diskPrimitive (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0) :
    AnalyticOnNhd ℂ (diskPrimitive μ) (ball 0 r) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_ball
  rw [mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_diskPrimitive hμ hz).differentiableAt.differentiableWithinAt

theorem analytic_re_diskPrimitive (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0) :
    AnalyticOnNhd ℝ (fun z ↦ (diskPrimitive μ z).re) (ball 0 r) := by
  intro z hz
  exact (Complex.reCLM.analyticAt _).comp ((analytic_diskPrimitive hμ z hz).restrictScalars (𝕜 := ℝ))

theorem re_diskPrimitive (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hz : ‖z‖ < r) :
    (diskPrimitive μ z).re = ∫ x, Real.log ‖1-z*x‖ ∂(μ : Measure ℂ) := by
  have he := integral_re (integrable_diskLog hμ hz)
  simpa only [diskPrimitive, RCLike.re_to_complex, Complex.log_re] using he.symm

end HeunSpectralTrees.Selection
