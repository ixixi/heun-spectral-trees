module

public import HeunSpectralTrees.Periods.Residue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extraction of a polynomial coefficient by the band contour
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Metric
open scoped Topology Real

theorem iteratedDeriv_eval (p : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun x => p.eval x) = fun x => (derivative^[m] p).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext (fun _ => Polynomial.deriv _)

theorem contour_coefficient {r : ℝ} (hr : 0 < r) (p : ℂ[X]) (m : ℕ) :
    (∮ z in C(0, r), ((1 : ℂ) / z ^ (m + 1)) * p.eval z) =
      (2 * π * Complex.I : ℂ) * p.coeff m := by
  have hd : DifferentiableOn ℂ (fun z => p.eval z) (closedBall 0 r) :=
    fun z _ => (p.hasDerivAt z).differentiableAt.differentiableWithinAt
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr m
  simp only [sub_zero, smul_eq_mul, iteratedDeriv_eval, ← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul] at hc
  rw [hc, ← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast m.factorial_ne_zero)]

theorem contour_summand {r : ℝ} (hr : 0 < r) (p : ℂ[X]) (m : ℕ) (t : ℂ) :
    (∮ z in C(0, r), (p.eval z / (t*z)) ^ m * (t*z)⁻¹) =
      (2 * π * Complex.I : ℂ) * ((p ^ m).coeff m / t ^ (m+1)) := by
  have h := contour_coefficient hr (p ^ m) m
  calc
    _ = ∮ z in C(0, r), (t ^ (m+1))⁻¹ * ((1 / z ^ (m+1)) * (p ^ m).eval z) := by
      refine circleIntegral.integral_congr hr.le (fun z _ => ?_)
      rw [eval_pow, div_pow, mul_pow, pow_succ, pow_succ]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [circleIntegral.integral_const_mul, h, div_eq_mul_inv]; ring

end HeunSpectralTrees.Periods
