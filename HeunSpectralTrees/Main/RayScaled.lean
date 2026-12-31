module

public import HeunSpectralTrees.Main.RayResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact rescaling of the normal jump at a regular time -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped Real

variable {a ε x : ℝ} {γ : ℝ → ℂ} {R : ℝ → ℂ}

def leftPoint (γ : ℝ → ℂ) (a ε : ℝ) : ℂ := γ a + ε * deriv γ a * I

def rightPoint (γ : ℝ → ℂ) (a ε : ℝ) : ℂ := γ a - ε * deriv γ a * I

theorem normal_product (γ : ℝ → ℂ) (a ε x : ℝ) (hd : dslope γ a (a+ε*x) ≠ 0) :
    (leftPoint γ a ε - γ (a+ε*x)) * (rightPoint γ a ε - γ (a+ε*x)) =
    ((ε:ℂ)*dslope γ a (a+ε*x))^2 *
      (secantRatio γ a (a+ε*x)^2 + (x:ℂ)^2) := by
  have hh := secant_product γ a (a+ε*x)
  rw [add_sub_cancel_left,ofReal_mul] at hh
  unfold leftPoint rightPoint secantRatio
  rw [show γ (a+ε*x) = (ε:ℂ)*x*dslope γ a (a+ε*x)+γ a from (eq_sub_iff_add_eq.mp hh).symm]
  field_simp
  ring_nf
  simp [I_sq]

theorem normal_kernel (hε : 0 < ε) (hd : dslope γ a (a+ε*x) ≠ 0)
    (hb : 1+x^2 ≤ 4 * ‖secantRatio γ a (a+ε*x)^2 + (x:ℂ)^2‖) :
    let u := a+ε*x
    leftPoint γ a ε ≠ γ u ∧ rightPoint γ a ε ≠ γ u ∧
    (ε:ℂ)*deriv γ a*(1/(leftPoint γ a ε - γ u) - 1/(rightPoint γ a ε - γ u)) =
    (-2*I)*secantRatio γ a u ^ 2 /(secantRatio γ a u ^ 2 + (x:ℂ)^2) := by
  intro u
  have hn : secantRatio γ a u^2 + (x:ℂ)^2 ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖secantRatio γ a (a+ε*x)^2 + (x:ℂ)^2‖
    nlinarith [sq_nonneg x]
  have hp : (leftPoint γ a ε - γ u) * (rightPoint γ a ε - γ u) ≠ 0 := by
    rw [normal_product γ a ε x hd]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr hε.ne') hd)) hn
  have hl := left_ne_zero_of_mul hp
  have hr := right_ne_zero_of_mul hp
  refine ⟨sub_ne_zero.mp hl,sub_ne_zero.mp hr,?_⟩
  rw [div_sub_div _ _ hl hr,normal_product γ a ε x hd]
  have hε' : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  rw [← mul_div_assoc,div_mul_eq_div_div,div_left_inj' hn]
  unfold secantRatio leftPoint rightPoint u
  field_simp
  ring

theorem scaledJump_integral (ha : 0 < a) (hr : R a = 1) (hc : ContinuousAt R a)
    (hmeas : Measurable R) {C : ℝ} (hC : 1 ≤ C) (hR : ∀ u, 0 ≤ u → ‖R u‖ ≤ C) :
    Tendsto (fun ε => ∫ x, scaledJump R a ε x) (𝓝[>] 0) (𝓝 ((-2*I)*(π:ℂ))) := by
  have hj : ∫ x : ℝ, (-2*I)*((1+x^2)⁻¹:ℝ) = (-2*I)*(π:ℂ) := by
    rw [integral_const_mul,integral_complex_ofReal,integral_univ_inv_one_add_sq]
  rw [← hj]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 8*C^2*(1+x^2)⁻¹) ?_
    ((scaledJump_bound hC hR hr hc).mono fun _ h => ae_of_all _ h)
    (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ (scaledJump_limit ha hr hc))
  refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
  unfold scaledJump
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
  fun_prop

end HeunSpectralTrees.Energy
