module

public import HeunSpectralTrees.Selection.SlopePass
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Real tests for the distributional slope inequality
-/

@[expose] public noncomputable section

open MeasureTheory Complex Filter Topology

namespace HeunSpectralTrees.Selection

variable {u p : ℂ → ℝ} {v : ℂ}

theorem barDiff_ofReal (hp : ContDiff ℝ 1 p) (z v : ℂ) :
    (barDiff (fun x ↦ (p x : ℂ)) z v).re = fderiv ℝ p z v := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    (hp.differentiable one_ne_zero z).hasFDerivAt
  have he : fderiv ℝ (fun x ↦ (p x : ℂ)) z = ofRealCLM.comp (fderiv ℝ p z) := hd.fderiv
  simp only [barDiff, he, ContinuousLinearMap.comp_apply, ofRealCLM_apply, add_re,
    ofReal_re, mul_re,I_re, I_im, ofReal_im, mul_zero,zero_mul,sub_zero, add_zero]

theorem contDiff_ofReal_test (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (fun z ↦ (p z : ℂ)) :=
  ofRealCLM.contDiff.comp hp

theorem tsupport_ofReal_test (p : ℂ → ℝ) :
    tsupport (fun z ↦ (p z : ℂ)) = tsupport p := by
  unfold tsupport
  congr 1
  ext z
  simp [Function.mem_support]

theorem real_test_of_complex (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (hu : LocallyIntegrable u volume)
    (ht : (∫ z, (u z:ℂ) * barDiff (fun x ↦ (p x:ℂ)) z v).re ≤ 0) :
    (∫ z, u z * fderiv ℝ p z v) ≤ 0 := by
  let φ := fun z ↦ (p z:ℂ)
  have hφ := contDiff_ofReal_test hp
  have hφc : HasCompactSupport φ := by
    rw [HasCompactSupport,tsupport_ofReal_test]
    exact hc
  have hcont : Continuous (fun z ↦ barDiff φ z v) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      (continuous_const.mul ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hs : HasCompactSupport (fun z ↦ barDiff φ z v) :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact
      fun _ hz ↦ by_contra fun h ↦ hz (barDiff_outside v h)
  have hi : Integrable (fun z ↦ (u z:ℂ) * barDiff φ z v) volume :=
    by simpa only [Complex.real_smul] using hu.integrable_smul_right_of_hasCompactSupport hcont hs
  have he := integral_re hi
  simp only [RCLike.re_to_complex, mul_re, ofReal_re,ofReal_im, zero_mul,sub_zero,
    φ,barDiff_ofReal hp] at he
  exact he.trans_le ht

end HeunSpectralTrees.Selection
