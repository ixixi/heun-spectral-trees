module
public import HeunSpectralTrees.Phase.SingleKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the odd component by subtracting a constant on the arc. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase
open Real Complex intervalIntegral

theorem odd_integral : (∫ t in (0:ℝ)..1, (1-2*t)^2) = 1/3 := by
  have e : (fun t : ℝ => (1-2*t)^2) = fun t => 1 - 4*t + 4*t^2 := by
    funext t
    ring
  rw [e,integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_const,integral_const_mul,integral_const_mul,integral_pow,integral_id]
  norm_num

theorem odd_universal (a : ℝ) : ‖B₀ a-B₁ a‖ ≤ 2/3 := by
  rw [odd_eq a 0]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ((1-2*t)^2+1)/2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · refine Filter.Eventually.of_forall fun t _ => ?_
        rw [sub_zero,norm_mul,kernel_norm,mul_one,norm_real,Real.norm_eq_abs]
        have h := sq_nonneg (|1-2*t|-1)
        nlinarith only [h,sq_abs (1-2*t)]
      · exact Continuous.intervalIntegrable (by fun_prop) ..
    _ = _ := by
      rw [integral_div,integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
        intervalIntegrable_const,integral_const,odd_integral]
      norm_num

theorem midpoint {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖kernel a t - kernel a (1/2)‖ ≤ π*a* |1-2*t| := by
  let d := π*a*(1-2*t)
  have e : kernel a t = kernel a (1/2)*Complex.exp (I*d) := by
    unfold kernel d
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e,← mul_sub_one,norm_mul,kernel_norm,one_mul]
  have h : ‖Complex.exp (I*d)-1‖ ≤ |d| := by
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := d)
  simpa only [d,abs_mul,abs_of_pos pi_pos,abs_of_nonneg ha] using h

theorem odd_small {a : ℝ} (ha : 0 ≤ a) : ‖B₀ a-B₁ a‖ ≤ π*a/3 := by
  rw [odd_eq a (kernel a (1/2))]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, π*a*(1-2*t)^2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · refine Filter.Eventually.of_forall fun t _ => ?_
        rw [norm_mul,norm_real,Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (midpoint ha t) (abs_nonneg _)).trans ?_
        rw [mul_left_comm,abs_mul_abs_self,sq]
      · exact Continuous.intervalIntegrable (by fun_prop) ..
    _ = _ := by rw [integral_const_mul,odd_integral]; ring

end HeunSpectralTrees.Phase
