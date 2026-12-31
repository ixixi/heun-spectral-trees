module

public import HeunSpectralTrees.Main.RayTest
public import HeunSpectralTrees.Selection.ChartSmooth
import Mathlib.Tactic.Ring

/-! # Convolution of a smooth test with the Cauchy kernel -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Complex Selection ContinuousLinearMap
open scoped ComplexConjugate Convolution

variable {φ : ℂ → ℂ}

def poleMoment (φ : ℂ → ℂ) (x : ℂ) : ℂ := ∫ z, 1/(z-x) * φ z

theorem poleMoment_conv (φ : ℂ → ℂ) :
    poleMoment φ = (-(fun z : ℂ => 1 / z)) ⋆[lsmul ℝ ℂ, volume] φ := by
  funext x
  rw [poleMoment,convolution_eq_swap]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change 1/(z-x) * φ z = -(1/(x-z)) * φ z
  rw [← neg_sub x z,div_neg_eq_neg_div]

theorem poleMoment_diff (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (poleMoment φ) := by
  rw [poleMoment_conv]
  exact hc.contDiff_convolution_right (lsmul ℝ ℂ) locallyIntegrable_cauchyKernel.neg hp

theorem poleMoment_derivative (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ) (x v : ℂ) :
    fderiv ℝ (poleMoment φ) x v = poleMoment (fun z => fderiv ℝ φ z v) x := by
  have h := hc.hasFDerivAt_convolution_right (lsmul ℝ ℂ) locallyIntegrable_cauchyKernel.neg hp x
  rw [poleMoment_conv,h.fderiv,convolution_precompR_apply _ locallyIntegrable_cauchyKernel.neg
    (hc.fderiv ℝ) (hp.continuous_fderiv one_ne_zero),poleMoment_conv]

theorem poleMoment_identity (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ) (x v : ℂ) :
    2 * fderiv ℝ (poleMoment φ) x v =
      v * poleMoment (holTest φ) x - conj v * ((2*Real.pi:ℝ):ℂ) * φ x := by
  have h (a : ℂ) : Integrable (fun z => 1/(z-x) * fderiv ℝ φ z a) volume :=
    pole_test_integrable ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      hc.isCompact ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ a)) x
  have hh : Integrable (fun z => 1/(z-x) * holTest φ z) volume := by
    simp_rw [holTest,mul_sub,mul_left_comm (1/(_-x)) I]
    exact (h 1).sub ((h I).const_mul I)
  have hb : Integrable (fun z => 1/(z-x) * barDiff φ z 1) volume := by
    simp_rw [barDiff,mul_one,mul_add,mul_left_comm (1/(_-x)) I]
    exact (h 1).add ((h I).const_mul I)
  rw [poleMoment_derivative hc hp,show v * poleMoment (holTest φ) x -
      conj v * ((2*Real.pi:ℝ):ℂ) * φ x = v * poleMoment (holTest φ) x +
      conj v * (-((2*Real.pi:ℝ):ℂ) * φ x) by ring,← complex_pole_test hc hp]
  unfold poleMoment
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hh.const_mul v) (hb.const_mul (conj v))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [mul_left_comm (2:ℂ),direction_formula]
  ring

end HeunSpectralTrees.Energy
