module

public import HeunSpectralTrees.Selection.ChartDistribution
import Mathlib.Tactic.Ring

/-! # Analytic fields and the antiholomorphic derivative of test functions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Complex MeasureTheory Filter Selection
open scoped Topology ComplexConjugate

variable {p q : ℂ → ℝ} {w F : ℂ → ℂ} {z : ℂ}

theorem barDiff_vanish (ha : AnalyticAt ℂ F z) : barDiff F z 1 = 0 := by
  rw [barDiff,(ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,mul_one,one_mul,← mul_assoc,I_mul_I,neg_one_mul,
    add_neg_cancel]

theorem analytic_barTest (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (ha : ∀ z ∈ tsupport p, AnalyticAt ℂ F z) :
    Integrable (fun z => F z * barTest p z) volume ∧ (∫ z, F z * barTest p z) = 0 := by
  have hs := tsupport_ofReal_test p
  have hφc : HasCompactSupport (fun x ↦ (p x:ℂ)) := by rwa [HasCompactSupport,hs]
  have hd : ∀ z ∈ tsupport (fun x ↦ (p x:ℂ)), ContDiffAt ℝ 1 F z := by
    rw [hs]
    exact fun z hz => ((ha z hz).contDiffAt (n := 1)).restrict_scalars ℝ
  have h := (integrate_barDiff 1 hφc (contDiff_ofReal_test hp) hd).2
  simp only [barTest_ofReal hp] at h
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport p) ?_).mp
    · have hf : ContinuousOn F (tsupport p) :=
        fun z hz => (ha z hz).continuousAt.continuousWithinAt
      exact (hf.mul (barTest_continuous hp).continuousOn).integrableOn_compact hc
    · exact fun z hz => barTest_support _ (right_ne_zero_of_mul hz)
  · rw [h,neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hz : p z = 0
    · simp [hz]
    rw [barDiff_vanish (ha z (subset_tsupport p hz)),zero_mul]
    rfl

theorem real_direction (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v = v.re * L 1 + v.im * L I := by
  calc
    _ = L (v.re • (1:ℂ) + v.im • I) := by simp [real_smul]
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem barTest_comp (hq : ContDiff ℝ 1 q) (hw : AnalyticAt ℂ w z)
    (he : p =ᶠ[𝓝 z] (q ∘ w)) :
    barTest p z = conj (deriv w z) * barTest q (w z) := by
  have hd := (((hq.differentiable one_ne_zero (w z)).hasFDerivAt).comp z
    (hw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq he
  rw [barTest,hd.fderiv,barTest]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,one_mul]
  rw [real_direction _ (deriv w z),real_direction _ (I * deriv w z)]
  apply Complex.ext <;> simp
  ring

end HeunSpectralTrees.Periods
