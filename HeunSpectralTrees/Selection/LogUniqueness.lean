module

public import HeunSpectralTrees.Selection.ApproximateIdentity
public import HeunSpectralTrees.Selection.CircularLog

/-!
# Uniqueness of a compactly supported probability from its log potential
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Real

namespace HeunSpectralTrees.Selection

/-- A positive kernel of arbitrarily small support from two circle means. -/
def logBump (r : ℝ) (z : ℂ) : ℝ := clippedLog r z - clippedLog (r/2) z

variable {μ ν : ProbabilityMeasure ℂ} {R r : ℝ}

theorem continuous_logBump (hr : 0 < r) : Continuous (logBump r) :=
  (continuous_clippedLog hr).sub (continuous_clippedLog (half_pos hr))

theorem logBump_zero (hr : 0 < r) (z : ℂ) (hz : r ≤ ‖z‖) : logBump r z = 0 := by
  rw [logBump, clippedLog, clippedLog, max_eq_right hz,
    max_eq_right ((half_lt_self hr).le.trans hz), sub_self]

theorem logBump_nonneg (hr : 0 < r) (z : ℂ) : 0 ≤ logBump r z := by
  apply sub_nonneg.mpr
  exact log_le_log ((half_pos hr).trans_le (le_max_left _ _))
    (max_le_max_right _ (half_lt_self hr).le)

theorem logBump_integrable (hr : 0 < r) : Integrable (logBump r) volume := by
  apply (continuous_logBump hr).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) r)
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  exact (lt_of_not_ge fun h ↦ hz (logBump_zero hr z h)).le

theorem integral_logBump_pos (hr : 0 < r) : 0 < ∫ z, logBump r z := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (continuous_logBump hr)
    (logBump_integrable hr) (logBump_nonneg hr)
  rw [logBump, clippedLog, clippedLog, norm_zero, max_eq_left hr.le,
      max_eq_left (half_pos hr).le]
  exact sub_ne_zero.mpr (log_lt_log (half_pos hr) (half_lt_self hr)).ne'

theorem average_logBump (hr : 0 < r) (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0) (z : ℂ) :
    average μ (logBump r) z = average μ (clippedLog r) z - average μ (clippedLog (r/2)) z := by
  have hi (s : ℝ) (hs : 0 < s) :
      Integrable (fun x ↦ clippedLog s (z-x)) (μ : Measure ℂ) := by
    have hmem : ∀ᵐ x ∂(μ : Measure ℂ), x ∈ closedBall 0 R := hμ
    have hc := (continuous_clippedLog hs).comp ((continuous_const (y := z)).sub continuous_id)
    have hint := hc.continuousOn.integrableOn_compact (μ := (μ : Measure ℂ))
      (isCompact_closedBall 0 R)
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hmem] at hint
    exact hint
  exact integral_sub (hi r hr) (hi (r/2) (half_pos hr))

theorem eq_of_ae_logKernel_eq
    (hμ : (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hν : (ν : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (h : logKernel μ =ᵐ[volume] logKernel ν) :
    μ = ν := by
  refine eq_of_ae_average_eq fun s hs ↦ ⟨logBump s, (continuous_logBump hs).measurable,
    logBump_integrable hs, logBump_nonneg hs, integral_logBump_pos hs, logBump_zero hs, ?_⟩
  filter_upwards [ae_average_clippedLog_eq hs hμ hν h,
    ae_average_clippedLog_eq (half_pos hs) hμ hν h] with z hz hz'
  rw [average_logBump hs hμ, average_logBump hs hν, hz, hz']

end HeunSpectralTrees.Selection
