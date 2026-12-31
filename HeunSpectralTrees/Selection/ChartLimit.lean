module

public import HeunSpectralTrees.Selection.ChartTest
public import HeunSpectralTrees.Selection.ChartDecay
public import HeunSpectralTrees.Selection.ChartDominated

/-!
# Logarithmic and Cauchy tests for a single pole
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {K : Set ℂ}

theorem chartPotential_limit (hk : IsCompact K) (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    {p : ℂ → ℝ} (hp : Continuous p) (hs : Function.support p ⊆ K) :
    Tendsto (fun n ↦ ∫ z, chartPotential (slopeEps n) w z * p z) atTop
      (𝓝 (∫ z, Real.log ‖w z‖ * p z)) := by
  have hw' : ContinuousOn w K := fun _ hz ↦ (hw _ hz).continuousAt.continuousWithinAt
  have hi := integrableOn_pullback hk hw hinj hd
    (locallyIntegrable_logKernel.integrableOn_isCompact (hk.image_of_continuousOn hw'))
  have hj : IntegrableOn (fun z ↦ ‖w z‖^2 + 1 + ‖Real.log ‖w z‖‖) K volume :=
    (((hw'.norm.pow 2).add continuousOn_const).integrableOn_compact hk).add (Integrable.norm hi)
  refine compact_test_limit hk hp hs (fun n z hz ↦
    (chartPotential_contDiffAt (slopeEps_pos n) (hw z hz)).continuousAt.continuousWithinAt)
    hj (fun n ↦ ?_) ?_
  · have hle : slopeEps n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    filter_upwards [ae_chart_ne_zero hk hinj] with z hz
    exact regPotential_bound (slopeEps_pos n) hle hz
  · filter_upwards [ae_chart_ne_zero hk hinj] with z hz
    exact (regPotential_limit hz).comp tendsto_slopeEps

theorem chartField_limit {E : Type*} [NormedField E] [NormedSpace ℝ E]
    (hk : IsCompact K) (hw : ∀ z ∈ K, AnalyticAt ℂ w z)
    (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    {p : ℂ → E} (hp : Continuous p) (hs : Function.support p ⊆ K)
    (L : ℂ →L[ℝ] E) :
    Tendsto (fun n ↦ ∫ z, L (chartField (slopeEps n) w z) * p z) atTop
      (𝓝 (∫ z, L (deriv w z * (1 / w z)) * p z)) := by
  have hw' : ContinuousOn w K := fun _ hz ↦ (hw _ hz).continuousAt.continuousWithinAt
  have hwd : ContinuousOn (deriv w) K := fun _ hz ↦
    (hw _ hz).deriv.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hwd
  have hi := integrableOn_pullback hk hw hinj hd
    (locallyIntegrable_invNorm.integrableOn_isCompact (hk.image_of_continuousOn hw'))
  have hj : IntegrableOn (fun z ↦ ‖L‖ * (C * ‖w z‖⁻¹)) K volume :=
    (Integrable.const_mul hi C).const_mul _
  refine compact_test_limit hk hp hs (fun n z hz ↦
    (L.continuous.continuousAt.comp
      (chartField_contDiffAt (slopeEps_pos n) (hw z hz)).continuousAt).continuousWithinAt)
    hj (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [chartField,norm_mul]
    exact mul_le_mul (hC z hz) (regField_bound (slopeEps_pos n) _)
      (norm_nonneg _) ((norm_nonneg _).trans (hC z hz))
  · filter_upwards [ae_chart_ne_zero hk hinj] with z hz
    exact (L.continuous.tendsto _).comp
      (((regField_limit hz).comp tendsto_slopeEps).const_mul (deriv w z))

end HeunSpectralTrees.Selection
