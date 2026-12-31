module

public import HeunSpectralTrees.Selection.ChartPositive

/-!
# Weak derivative of a logarithmic potential in a regular chart
-/

@[expose] public noncomputable section

open MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {U K : Set ℂ} {μ : ProbabilityMeasure ℂ}

theorem derivative_pole (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0) (x : ℂ) :
    ChartDerivative (fun z ↦ Real.log ‖w z-x‖) (pulledPole w x) U := by
  intro v p hc hp hs
  have ht := chart_pole_derivative (w := fun z ↦ w z-x)
    (fun z hz ↦ (hw z hz).sub analyticAt_const)
    (fun z hz u hu he ↦ hinj hz hu (sub_left_inj.mp he))
    (fun z hz ↦ by rw [deriv_sub_pole x (hw z hz)]; exact hd z hz)
    v p hc hp hs
  rw [ht,neg_inj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [pulledPole]
  by_cases hz : p z = 0
  · simp [hz]
  rw [deriv_sub_pole x (hw z (hs (subset_tsupport p hz)))]

theorem integrable_tested_pole (hk : IsCompact K)
    (hw : ∀ z ∈ K, AnalyticAt ℂ w z) (hinj : Set.InjOn w K) (hd : ∀ z ∈ K, deriv w z ≠ 0)
    {p : ℂ → ℂ} (hp : Continuous p) (hps : Function.support p ⊆ K) (x : ℂ) :
    Integrable (fun z ↦ pulledPole w x z * p z) volume := by
  let q := fun z ↦ w z - x
  have hq : ∀ z ∈ K, AnalyticAt ℂ q z := fun z hz ↦ (hw z hz).sub analyticAt_const
  have hqc : ContinuousOn q K := fun z hz ↦ (hq z hz).continuousAt.continuousWithinAt
  have hqi : Set.InjOn q K := fun z hz u hu he ↦ hinj hz hu (sub_left_inj.mp he)
  have hqd : ∀ z ∈ K, deriv q z ≠ 0 :=
    fun z hz ↦ by rw [deriv_sub_pole x (hw z hz)]; exact hd z hz
  have hI := integrableOn_pullback hk hq hqi hqd
    (locallyIntegrable_cauchyKernel.integrableOn_isCompact (hk.image_of_continuousOn hqc))
  have hd' : ContinuousOn (fun z ↦ deriv w z * p z) K :=
    (show ContinuousOn (deriv w) K from
      fun z hz ↦ (hw z hz).deriv.continuousAt.continuousWithinAt).mul hp.continuousOn
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd'
  have h := Integrable.bdd_mul hI (hd'.aestronglyMeasurable hk.measurableSet)
    ((ae_restrict_mem hk.measurableSet).mono hC)
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp ?_
  · exact fun _ hz ↦ hps (right_ne_zero_of_mul hz)
  · simp only [pulledPole, mul_right_comm (deriv w _) _ (p _)]
    exact h

theorem chartDerivative_pulledField (hm : Measurable w)
    (hw : AnalyticOnNhd ℂ w U)
    (hinj : Set.InjOn w U) (hd : ∀ z ∈ U, deriv w z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support) :
    ChartDerivative (fun z ↦ logKernel μ (w z)) (pulledField μ w) U := by
  intro v p hc hp hsub
  have ht := chart_weight_fubini hm hc.isCompact (fun z hz ↦ hw z (hsub hz))
    (hinj.mono hsub) (fun z hz ↦ hd z (hsub hz)) hs (by fun_prop) locallyIntegrable_logKernel
    (((hp.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))).continuousOn)
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v))
  let q := fun z ↦ v * (p z:ℂ)
  have hq : Continuous q := continuous_const.mul (continuous_ofReal.comp hp.continuous)
  have hqs : Function.support q ⊆ tsupport p :=
    fun _ hz ↦ subset_tsupport p (ofReal_ne_zero.mp (right_ne_zero_of_mul hz))
  obtain ⟨hi₁,hi₂,he⟩ := pulledField_fubini hm hc.isCompact (fun z hz ↦ hw z (hsub hz))
    (hinj.mono hsub) (fun z hz ↦ hd z (hsub hz)) hs hq hqs
  have hi₃ (x : ℂ) := integrable_tested_pole hc.isCompact (fun z hz ↦ hw z (hsub hz))
    (hinj.mono hsub) (fun z hz ↦ hd z (hsub hz)) hq hqs x
  have h := congrArg Complex.re he
  have hre {f : ℂ → ℂ} {ν : Measure ℂ} (hi : Integrable f ν) :
      (∫ z, f z ∂ν).re = ∫ z, (f z).re ∂ν := (integral_re hi).symm
  rw [hre hi₁, hre hi₂] at h
  simp_rw [fun x ↦ hre (hi₃ x)] at h
  simp only [q,← mul_assoc,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h
  have hleft := ht.2.2
  simp only [mul_comm (fderiv ℝ p _ _),average] at hleft
  unfold logKernel
  rw [hleft]
  have hright := fun x ↦ derivative_pole hw hinj hd x v p hc hp hsub
  simp_rw [hright]
  rw [integral_neg]
  simpa only [mul_re] using congrArg Neg.neg h.symm

end HeunSpectralTrees.Selection
