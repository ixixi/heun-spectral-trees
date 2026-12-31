module

public import HeunSpectralTrees.Selection.ChartDistribution
public import HeunSpectralTrees.Selection.ChartWeakGradient
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Cauchy formula for compactly supported complex tests
-/

@[expose] public noncomputable section

open MeasureTheory Complex Filter Topology Set

namespace HeunSpectralTrees.Selection

variable {p : ℂ → ℂ} {x : ℂ}

def complexBar (p : ℂ → ℂ) (z : ℂ) := barDiff p z 1

theorem complexBar_continuous (hp : ContDiff ℝ 1 p) : Continuous (complexBar p) :=
  ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
    (continuous_const.mul ((hp.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem complexBar_compact (hc : HasCompactSupport p) : HasCompactSupport (complexBar p) :=
  HasCompactSupport.of_support_subset_isCompact hc.isCompact
    fun _ hz ↦ by_contra fun h ↦ hz (barDiff_outside 1 h)

theorem complexBar_holomorphic (hp : DifferentiableAt ℂ p x) : complexBar p x = 0 := by
  rw [complexBar,barDiff,(hp.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [← mul_assoc,I_mul_I]

theorem complexBar_re_im (hp : ContDiff ℝ 1 p) (z : ℂ) :
    complexBar p z = barTest (re ∘ p) z + I * barTest (im ∘ p) z := by
  have hr := (reCLM.hasFDerivAt.comp z (hp.differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hi := (imCLM.hasFDerivAt.comp z (hp.differentiable one_ne_zero z).hasFDerivAt).fderiv
  change fderiv ℝ (re ∘ p) z = _ at hr
  change fderiv ℝ (im ∘ p) z = _ at hi
  rw [complexBar,barDiff,mul_one,barTest,barTest,hr,hi]
  simp only [ContinuousLinearMap.comp_apply,reCLM_apply,imCLM_apply]
  apply Complex.ext <;> simp
  ring

theorem real_pole_integrable {q : ℂ → ℝ} (hc : HasCompactSupport q)
    (hq : ContDiff ℝ 1 q) (x : ℂ) : Integrable (fun z ↦ 1/(z-x) * barTest q z) volume := by
  simpa only [pulledPole,deriv_id,id_eq,one_mul] using integrable_tested_pole
    (w := id) hc.isCompact (fun _ _ ↦ analyticAt_id) (injOn_id _) (fun _ _ ↦ by simp)
    (barTest_continuous hq) (barTest_support q) x

theorem complex_test_pole (hc : HasCompactSupport p) (hp : ContDiff ℝ 1 p) (x : ℂ) :
    (∫ z, 1/(z-x) * complexBar p z) = -((2*Real.pi:ℝ):ℂ) * p x := by
  have hr : ContDiff ℝ 1 (re ∘ p) := reCLM.contDiff.comp hp
  have hi : ContDiff ℝ 1 (im ∘ p) := imCLM.contDiff.comp hp
  have hrc : HasCompactSupport (re ∘ p) := hc.comp_left (show re 0 = 0 from rfl)
  have hic : HasCompactSupport (im ∘ p) := hc.comp_left (show im 0 = 0 from rfl)
  simp_rw [complexBar_re_im hp,mul_add,← mul_assoc (1/(_-x)) I,
    mul_comm (1/(_-x)) I,mul_assoc I (1/(_-x))]
  rw [integral_add (real_pole_integrable hrc hr x) ((real_pole_integrable hic hi x).const_mul I),
    integral_const_mul,pole_barTest hrc hr,pole_barTest hic hi]
  simp only [Function.comp_apply,ofReal_mul,ofReal_ofNat]
  linear_combination -((2:ℂ)*Real.pi) * re_add_im (p x)

end HeunSpectralTrees.Selection
