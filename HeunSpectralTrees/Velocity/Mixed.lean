module
public import HeunSpectralTrees.Velocity.Energy
import Mathlib.Tactic.Linarith

/-! Center the velocity under the angular integral. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity
open MeasureTheory Filter Set Real Topology intervalIntegral

variable {f a ft g b gt v : ℝ → ℝ → ℝ}

theorem product_bound {a b c : ℝ} : 2*|c*a| ≤ a^2+b^2+c^2 := by
  rcases le_total 0 (c*a) with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg b,sq_nonneg (a-c)]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg b,sq_nonneg (a+c)]

theorem mixed (hf : Regular f a ft) (hg : Regular g b gt)
    {t : ℝ} (hv : Continuous (v t)) (c : ℝ) :
    2*|cross v a t| ≤ energy a b t + (∫ w in (0:ℝ)..1,(v t (2*π*w)-c)^2) := by
  let h := fun w => (v t (2*π*w)-c)*a t (2*π*w)
  have hi : IntervalIntegrable h volume 0 1 := by
    apply (angleInt hf t).continuousOn_mul
    exact (show Continuous (fun w => v t (2*π*w)-c) by fun_prop).continuousOn
  have he : cross v a t = ∫ w in (0:ℝ)..1,h w := by
    unfold h cross
    simp_rw [sub_mul]
    rw [integral_sub (crossInt hf hv) ((angleInt hf t).const_mul c),intervalIntegral.integral_const_mul,
      angle_zero hf t,mul_zero,sub_zero]
  have hc : Continuous (fun w => (v t (2*π*w)-c)^2) := by fun_prop
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs zero_le_one)
    (show (0:ℝ) ≤ 2 by norm_num)).trans
  unfold energy
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (energyInt hf hg t) (hc.intervalIntegrable ..)]
  exact integral_mono_on zero_le_one (hi.abs.const_mul _) ((energyInt hf hg t).add
    (hc.intervalIntegrable ..)) fun _ _ => product_bound

end HeunSpectralTrees.Velocity
