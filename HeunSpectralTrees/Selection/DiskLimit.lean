module

public import HeunSpectralTrees.Selection.Reciprocal
public import HeunSpectralTrees.Selection.DiskPrimitive
public import HeunSpectralTrees.Selection.CompactTest

/-!
# Real analytic limits from reciprocal roots
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Real

namespace HeunSpectralTrees.Selection

variable {r : ℝ} {z : ℂ} {μ : ProbabilityMeasure ℂ} {μs : ℕ → ProbabilityMeasure ℂ}

theorem tendsto_re_diskPrimitive (hw : Tendsto μs atTop (𝓝 μ))
    (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hμs : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hz : ‖z‖ < r) :
    Tendsto (fun i ↦ (diskPrimitive (μs i) z).re) atTop (𝓝 (diskPrimitive μ z).re) := by
  have hc : ContinuousOn (fun x ↦ Real.log ‖1-z*x‖) (closedBall 0 r⁻¹) := by
    exact (continuous_const.sub (continuous_const.mul continuous_id')).norm.continuousOn.log
      fun _ hx ↦ norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (disk_slit hz hx))
  rw [re_diskPrimitive hμ hz]
  refine (integral_tendsto_on_compact (isCompact_closedBall _ _) hc hμ hμs hw).congr' ?_
  filter_upwards [hμs] with i hi
  exact (re_diskPrimitive hi hz).symm

theorem diskPrimitive_eq_logKernel (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hz : ‖z‖ < r) (hz₀ : z ≠ 0) :
    (diskPrimitive μ z).re = log ‖z‖ + logKernel μ z⁻¹ := by
  have hc : ContinuousOn (fun x ↦ Real.log ‖1-z*x‖) (closedBall 0 r⁻¹) := by
    exact (continuous_const.sub (continuous_const.mul continuous_id')).norm.continuousOn.log
      fun _ hx ↦ norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (disk_slit hz hx))
  have hi := hc.integrableOn_compact (μ := (μ : Measure ℂ)) (isCompact_closedBall _ _)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)] at hi
  rw [re_diskPrimitive hμ hz, ← sub_eq_iff_eq_add', logKernel]
  have hconst := integral_const (μ := (μ : Measure ℂ)) (log ‖z‖)
  rw [probReal_univ, one_smul] at hconst
  rw [← hconst, ← integral_sub hi (integrable_const _)]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 r⁻¹ from ae_iff.mpr hμ] with x hx
  have hmul : 1-z*x = z * (z⁻¹ - x) := by rw [mul_sub, mul_inv_cancel₀ hz₀]
  have hne := Complex.slitPlane_ne_zero (disk_slit hz hx)
  rw [hmul] at hne
  rw [hmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz₀)
    (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hne)), add_sub_cancel_left]

variable {d : ℕ} {p : ℂ[X]}

theorem reciprocal_concentration (hd : 0 < d) (hp : p.natDegree ≤ d) (hr : 0 < r)
    (hne : ∀ z : ℂ, ‖z‖ < r → p.eval z ≠ 0) :
    (zeroMeasure (p.reflect d) : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0 := by
  refine zeroMeasure_compl_eq_zero ?_ (reciprocal_roots_subset hp hr hne)
  rwa [reciprocal_degree hp (hne 0 (by simpa using hr))]

theorem reciprocal_re_diskPrimitive (hd : 0 < d) (hp : p.natDegree ≤ d)
    (hne : ∀ z : ℂ, ‖z‖ < r → p.eval z ≠ 0) (hz : ‖z‖ < r) :
    log ‖p.eval z‖ / d = log ‖p.eval 0‖ / d +
      (diskPrimitive (zeroMeasure (p.reflect d)) z).re := by
  by_cases hz₀ : z = 0
  · simp [hz₀,diskPrimitive]
  have hr := (norm_nonneg _).trans_lt hz
  rw [diskPrimitive_eq_logKernel (reciprocal_concentration hd hp hr hne) hz hz₀,
    ← sub_eq_iff_eq_add']
  exact reciprocal_log_difference hd hp (hne _ (by simpa using hr)) hz₀ (hne _ hz)

end HeunSpectralTrees.Selection
