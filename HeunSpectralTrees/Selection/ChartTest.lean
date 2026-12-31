module

public import HeunSpectralTrees.Selection.ChartPullback
public import HeunSpectralTrees.Selection.RealTest
public import HeunSpectralTrees.Selection.ChartPrimitive

/-!
# Integration by parts in a regular chart
-/

@[expose] public noncomputable section

open Complex MeasureTheory

namespace HeunSpectralTrees.Selection

variable {w : ℂ → ℂ} {p : ℂ → ℝ} {δ : ℝ}

def barTest (p : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ p z 1 + I * fderiv ℝ p z I

theorem barTest_ofReal (hp : ContDiff ℝ 1 p) (z : ℂ) :
    barDiff (fun x ↦ (p x : ℂ)) z 1 = barTest p z := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    (hp.differentiable one_ne_zero z).hasFDerivAt
  have he : fderiv ℝ (fun x ↦ (p x : ℂ)) z = ofRealCLM.comp (fderiv ℝ p z) := hd.fderiv
  simp only [barDiff,barTest,he, ContinuousLinearMap.comp_apply, ofRealCLM_apply,mul_one]

theorem chartField_test (hδ : 0 < δ) (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (hw : ∀ z ∈ tsupport p, AnalyticAt ℂ w z) :
    (∫ z, chartField δ w z * barTest p z) =
      -((∫ z, normSq (deriv w z) * (2*δ/(regSquare δ (w z))^2) * p z : ℝ) : ℂ) := by
  have hφ := contDiff_ofReal_test hp
  have hs := tsupport_ofReal_test p
  have hφc : HasCompactSupport (fun x ↦ (p x:ℂ)) := by rwa [HasCompactSupport,hs]
  have hd : ∀ z ∈ tsupport (fun x ↦ (p x:ℂ)), ContDiffAt ℝ 1 (chartField δ w) z := by
    rw [hs]
    exact fun _ hz ↦ chartField_contDiffAt hδ (hw _ hz)
  have h := (integrate_barDiff 1 hφc hφ hd).2
  simp only [barTest_ofReal hp] at h
  rw [h,neg_inj,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  by_cases hz : p z = 0
  · simp [hz]
  simp only [chartField_barDiff hδ (hw z (subset_tsupport p hz)),ofReal_mul]

theorem chartPotential_test (hδ : 0 < δ) (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (hw : ∀ z ∈ tsupport p, AnalyticAt ℂ w z) (v : ℂ) :
    (∫ z, chartPotential δ w z * fderiv ℝ p z v) =
      -(∫ z, (chartField δ w z*v).re * p z) := by
  have hd := fun z hz ↦ chartPotential_contDiffAt hδ (hw z hz)
  have hi (f g : ℂ → ℝ) (hf : ContinuousOn f (tsupport p)) (hg : Continuous g)
      (hs : Function.support g ⊆ tsupport p) : Integrable (fun z ↦ f z * g z) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport p) ?_).mp
    · exact (hf.mul hg.continuousOn).integrableOn_compact hc
    · exact fun z hz ↦ hs (right_ne_zero_of_mul hz)
  have hf : ContinuousOn (chartPotential δ w) (tsupport p) :=
    fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt
  have hf' : ContinuousOn (fun z ↦ fderiv ℝ (chartPotential δ w) z v) (tsupport p) :=
    fun z hz ↦ (((hd z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have h₁ := hi _ _ hf' hp.continuous (subset_tsupport _)
  have h₂ := hi _ _ hf ((hp.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v)))
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v))
  have h₃ := hi _ _ hf hp.continuous (subset_tsupport _)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun z hz ↦ (hd z hz).differentiableAt one_ne_zero) (fun z _ ↦ hp.differentiable one_ne_zero z)
  rw [h,neg_inj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  by_cases hz : p z = 0
  · simp [hz]
  rw [chartPotential_derivative hδ (hw z (subset_tsupport p hz))]

end HeunSpectralTrees.Selection
