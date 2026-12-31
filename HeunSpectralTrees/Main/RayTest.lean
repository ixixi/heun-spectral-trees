module

public import HeunSpectralTrees.Selection.ChartDistribution
public import HeunSpectralTrees.Selection.ChartWeakGradient
import Mathlib.Tactic.Ring

/-! # Complex tests of a pole source -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Complex Selection
open scoped ComplexConjugate

variable {φ : ℂ → ℂ}

/-- Twice the holomorphic derivative of a test function. -/
def holTest (φ : ℂ → ℂ) (z : ℂ) := fderiv ℝ φ z 1 - I * fderiv ℝ φ z I

theorem direction_formula (φ : ℂ → ℂ) (z v : ℂ) :
    2 * fderiv ℝ φ z v = v * holTest φ z + conj v * barDiff φ z 1 := by
  let L := fderiv ℝ φ z
  have h : L v = v.re * L 1 + v.im * L I := by
    calc
      L v = L (v.re • (1:ℂ) + v.im • I) := by simp [real_smul,re_add_im]
      _ = _ := by rw [map_add,map_smul,map_smul,real_smul,real_smul]
  have hc : conj v = (v.re:ℂ) - v.im * I := by rw [← re_add_im (conj v)];simp [sub_eq_add_neg]
  change 2 * L v = v * (L 1 - I * L I) + conj v * (L 1 + I * L (I*1))
  rw [h,hc,mul_one]
  conv_rhs => lhs; lhs; rw [← re_add_im v]
  ring_nf
  rw [I_sq]
  ring

theorem pole_test_integrable {p : ℂ → ℂ} (hp : Continuous p) {K : Set ℂ}
    (hK : IsCompact K) (hs : Function.support p ⊆ K) (x : ℂ) :
    Integrable (fun z => 1/(z-x) * p z) volume := by
  have h := integrable_tested_pole (w := id) hK (fun _ _ => analyticAt_id) (Set.injOn_id _)
    (fun z _ => by simp) hp hs x
  simpa only [pulledPole,deriv_id,one_mul,id_eq] using h

theorem barDiff_re_im (hp : ContDiff ℝ 1 φ) (z : ℂ) :
    barDiff φ z 1 = barTest (fun w => (φ w).re) z + I * barTest (fun w => (φ w).im) z := by
  have h := (hp.differentiable one_ne_zero z).hasFDerivAt
  have hr : fderiv ℝ (fun w => (φ w).re) z = reCLM.comp (fderiv ℝ φ z) :=
    (reCLM.hasFDerivAt.comp z h).fderiv
  have hi : fderiv ℝ (fun w => (φ w).im) z = imCLM.comp (fderiv ℝ φ z) :=
    (imCLM.hasFDerivAt.comp z h).fderiv
  simp only [barDiff,barTest,hr,hi,mul_one,ContinuousLinearMap.comp_apply,reCLM_apply,imCLM_apply]
  conv_lhs => lhs;rw [← re_add_im (fderiv ℝ φ z 1)]
  conv_lhs => rhs;rhs;rw [← re_add_im (fderiv ℝ φ z I)]
  ring

theorem complex_pole_test (hc : HasCompactSupport φ) (hp : ContDiff ℝ 1 φ) (x : ℂ) :
    (∫ z, 1/(z-x) * barDiff φ z 1) = -((2*Real.pi:ℝ):ℂ) * φ x := by
  have r : ContDiff ℝ 1 (fun w => (φ w).re) := reCLM.contDiff.comp hp
  have i : ContDiff ℝ 1 (fun w => (φ w).im) := imCLM.contDiff.comp hp
  have hr : HasCompactSupport (fun w => (φ w).re) := hc.comp_left (g := reCLM) (map_zero _)
  have hi : HasCompactSupport (fun w => (φ w).im) := hc.comp_left (g := imCLM) (map_zero _)
  have h₁ := pole_test_integrable (barTest_continuous r) hr.isCompact (barTest_support _) x
  have h₂ := pole_test_integrable (barTest_continuous i) hi.isCompact (barTest_support _) x
  simp_rw [barDiff_re_im hp,mul_add,mul_left_comm (1/(_-x)) I]
  rw [integral_add h₁ (h₂.const_mul I),integral_const_mul,pole_barTest hr r,pole_barTest hi i]
  conv_rhs => rhs;rw [← re_add_im (φ x)]
  push_cast
  ring

end HeunSpectralTrees.Energy
