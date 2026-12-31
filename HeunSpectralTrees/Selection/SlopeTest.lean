module

public import HeunSpectralTrees.Selection.SlopeLog
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# The integration by parts step of the finite-slope lemma
-/

@[expose] public noncomputable section

open MeasureTheory Complex

namespace HeunSpectralTrees.Selection

variable {F φ : ℂ → ℂ} {v : ℂ}

theorem test_product_integrable {G P : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hG : ContinuousOn G (tsupport φ))
    (hP : ContinuousOn P (tsupport φ)) (hp : Function.support P ⊆ tsupport φ) :
    Integrable (fun z ↦ G z * P z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hG.mul hP).integrableOn_compact hc
  · exact fun z hz ↦ hp (right_ne_zero_of_mul hz)

theorem integrate_barDiff (v : ℂ) (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hF : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 F z) :
    Integrable (fun z ↦ barDiff F z v * φ z) volume ∧
    (∫ z, F z * barDiff φ z v) = -∫ z, barDiff F z v * φ z := by
  have hFC : ContinuousOn F (tsupport φ) :=
    fun z hz ↦ (hF z hz).continuousAt.continuousWithinAt
  have hFC' (w : ℂ) : ContinuousOn (fun z ↦ fderiv ℝ F z w) (tsupport φ) :=
    fun z hz ↦ (((hF z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hpC' (w : ℂ) : Continuous (fun z ↦ fderiv ℝ φ z w) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₀ := test_product_integrable hc hFC hφ.continuous.continuousOn (subset_tsupport φ)
  have h₁ (w : ℂ) := test_product_integrable hc (hFC' w) hφ.continuous.continuousOn
    (subset_tsupport φ)
  have h₂ (w : ℂ) := test_product_integrable hc hFC (hpC' w).continuousOn
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ w))
  have he (w : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h₁ w) (h₂ w) h₀ (fun z hz ↦ (hF z hz).differentiableAt one_ne_zero)
      (fun z _ ↦ hφ.differentiable one_ne_zero z)
  have h₃ (z : ℂ) : barDiff F z v * φ z =
      fderiv ℝ F z v * φ z + I * (fderiv ℝ F z (I*v) * φ z) := by unfold barDiff; ring
  have h₄ (z : ℂ) : F z * barDiff φ z v =
      F z * fderiv ℝ φ z v + I * (F z * fderiv ℝ φ z (I*v)) := by unfold barDiff; ring
  simp only [h₃,h₄]
  refine ⟨(h₁ v).add ((h₁ (I*v)).const_mul _), ?_⟩
  rw [integral_add (h₂ v) ((h₂ (I*v)).const_mul _),
    integral_add (h₁ v) ((h₁ (I*v)).const_mul _),
    integral_const_mul, integral_const_mul,he v,he (I*v)]
  ring

theorem test_barDiff_nonpos (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ)
    (hp : ∀ z, ∃ b : ℝ, 0 ≤ b ∧ φ z = b)
    (hF : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 F z)
    (hbar : ∀ z ∈ tsupport φ, 0 ≤ (barDiff F z v).re) :
    (∫ z, F z * barDiff φ z v).re ≤ 0 := by
  obtain ⟨hi,he⟩ := integrate_barDiff v hc hφ hF
  rw [he, neg_re,neg_nonpos]
  have hr := integral_re hi
  simp only [RCLike.re_to_complex] at hr
  rw [← hr]
  refine integral_nonneg fun z ↦ ?_
  by_cases hz : φ z = 0
  · simp [hz]
  obtain ⟨b,hb,hb'⟩ := hp z
  rw [hb',mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero]
  exact mul_nonneg (hbar z (subset_tsupport φ hz)) hb

end HeunSpectralTrees.Selection
