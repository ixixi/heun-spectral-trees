module

public import HeunSpectralTrees.Main.LogAtom
import Mathlib.Tactic.Ring

/-! # The distributional Laplacian and the planar logarithmic potential -/

@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Filter MeasureTheory Complex Set
open scoped Real

variable {μ : ProbabilityMeasure ℂ} {p H : ℂ → ℝ}

theorem locally_integrable_potential (hs : IsCompact (μ : Measure ℂ).support) :
    LocallyIntegrable (logKernel μ) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact (chart_translated_integrable (w := id) measurable_id hK
    (fun _ _ ↦ analyticAt_id) (Set.injOn_id _) (fun _ _ ↦ by simp)
    hs (by fun_prop) locallyIntegrable_logKernel).integral_prod_left

theorem locally_integrable_transform (hs : IsCompact (μ : Measure ℂ).support) :
    LocallyIntegrable (cauchy μ) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact (chart_translated_integrable (w := id) measurable_id hK
    (fun _ _ ↦ analyticAt_id) (Set.injOn_id _) (fun _ _ ↦ by simp)
    hs (by fun_prop) locallyIntegrable_cauchyKernel).integral_prod_left

def partialTest (v : ℂ) (p : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ p z v

def testLaplacian (p : ℂ → ℝ) : ℂ → ℝ :=
  partialTest 1 (partialTest 1 p) + partialTest I (partialTest I p)

theorem partialTest_continuous (hp : ContDiff ℝ 1 p) (v : ℂ) :
    Continuous (partialTest v p) :=
  (hp.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem partialTest_smooth (hp : ContDiff ℝ 2 p) (v : ℂ) :
    ContDiff ℝ 1 (partialTest v p) :=
  (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem partialTest_pair (h : LocallyIntegrable H volume)
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (v : ℂ) :
    Integrable (fun z => H z * partialTest v p z) volume :=
  h.integrable_smul_right_of_hasCompactSupport (partialTest_continuous hp v)
    (hc.fderiv_apply ℝ v)

theorem constant_partialTest (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (v : ℂ) (c : ℝ) :
    (∫ z, c * partialTest v p z) = 0 := by
  have h₁ : Integrable (fun z => fderiv ℝ (fun _ : ℂ => c) z v * p z) volume := by
    simp
  have h₂ := partialTest_pair (locallyIntegrable_const c) hc hp v
  have h₃ := (locallyIntegrable_const c (μ := volume)).integrable_smul_right_of_hasCompactSupport
    hp.continuous hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
    (fun _ _ ↦ differentiableAt_const c) (fun z _ ↦ hp.differentiable one_ne_zero z)
  simpa [partialTest] using h

theorem potential_shift_gradient (hs : IsCompact (μ : Measure ℂ).support) (c : ℝ) :
    ChartDerivative (fun z => logKernel μ z + c) (cauchy μ) univ := by
  intro v p hc hp hu
  simp_rw [add_mul]
  change (∫ z, logKernel μ z * partialTest v p z + c * partialTest v p z) = _
  rw [integral_add (partialTest_pair (locally_integrable_potential hs) hc hp v)
      (partialTest_pair (locallyIntegrable_const c) hc hp v)]
  change _ + (∫ z, c * partialTest v p z) = _
  rw [constant_partialTest hc hp v c,add_zero]
  exact potential_gradient hs v p hc hp hu

theorem laplacian_of_gradient (hs : IsCompact (μ : Measure ℂ).support)
    (hi : LocallyIntegrable H volume) (hd : ChartDerivative H (cauchy μ) univ)
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 2 p) :
    (∫ z, H z * testLaplacian p z) = 2*π * ∫ z, p z ∂(μ : Measure ℂ) := by
  have h₁ (v : ℂ) := partialTest_pair hi (p := partialTest v p)
    (hc.fderiv_apply ℝ v) (partialTest_smooth hp v) v
  have h₂ (v : ℂ) := hd v (partialTest v p) (hc.fderiv_apply ℝ v)
    (partialTest_smooth hp v) (subset_univ _)
  have h₃ (v : ℂ) : Integrable (fun z => (cauchy μ z * v).re * partialTest v p z) volume := by
    have h : LocallyIntegrable (fun z => (cauchy μ z * v).re) volume := by
      apply locallyIntegrable_iff.mpr
      intro K hK
      exact (((locally_integrable_transform hs).integrableOn_isCompact hK).mul_const v).re
    exact partialTest_pair h hc (hp.of_le (by norm_num)) v
  obtain ⟨hι,h⟩ := cauchy_barTest hs hc (hp.of_le (by norm_num))
  have hr : (∫ z, (cauchy μ z * 1).re * partialTest 1 p z) +
      (∫ z, (cauchy μ z * I).re * partialTest I p z) =
        -(2*π * ∫ z, p z ∂(μ : Measure ℂ)) := by
    rw [← integral_add (h₃ 1) (h₃ I)]
    have h₀ := (integral_re hι).trans (congrArg re h)
    rw [neg_re,ofReal_re] at h₀
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h₀
    simp [partialTest,barTest,mul_re,sub_eq_add_neg]
  simp only [testLaplacian,Pi.add_apply,mul_add]
  rw [integral_add (h₁ 1) (h₁ I)]
  change (∫ z, H z * fderiv ℝ (partialTest 1 p) z 1) +
    (∫ z, H z * fderiv ℝ (partialTest I p) z I) = _
  rw [h₂ 1,h₂ I,← neg_add,hr,neg_neg]

theorem potential_laplacian (hs : IsCompact (μ : Measure ℂ).support) (c : ℝ)
    (hc : HasCompactSupport p) (hp : ContDiff ℝ 2 p) :
    (∫ z, (logKernel μ z + c) * testLaplacian p z) =
      2*π * ∫ z, p z ∂(μ : Measure ℂ) :=
  laplacian_of_gradient hs ((locally_integrable_potential hs).add (locallyIntegrable_const c))
    (potential_shift_gradient hs c) hc hp

end HeunSpectralTrees
