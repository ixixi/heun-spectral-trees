module

public import HeunSpectralTrees.Main.MomentFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring

/-! # Beta weights for the primitive at infinity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial

variable {a : ℝ} {k : ℕ}

def radialBeta (a : ℝ) (m : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^m*(1-x)^a

theorem radialBeta_zero (ha : 0 < a) : radialBeta a 0 = 1/(a+1) := by
  simp only [radialBeta,pow_zero,one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x^a),sub_self,sub_zero,
    integral_rpow (.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]

theorem radialBeta_derivative (ha : 0 < a) (m : ℕ) {x : ℝ} (hx : x ≤ 1) :
    HasDerivAt (fun y : ℝ => y^(m+1)*(1-y)^(a+1))
      (((m:ℝ)+1)*(x^m*(1-x)^a) - (1+a+(m+1))*(x^(m+1)*(1-x)^a)) x := by
  have h := (hasDerivAt_pow (m+1) x).mul
    (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=a+1) (.inr (by linarith)))
  convert h using 1
  simp only [Nat.cast_succ, Nat.add_sub_cancel, add_sub_cancel_right,
    Real.rpow_add_of_nonneg (sub_nonneg.mpr hx) ha.le zero_le_one, Real.rpow_one]
  ring

theorem radialBeta_continuous (ha : 0 < a) (m : ℕ) :
    Continuous (fun x : ℝ => x^m*(1-x)^a) :=
  (continuous_id.pow m).mul ((continuous_const.sub continuous_id).rpow_const
    fun _ => .inr ha.le)

theorem radialBeta_step (ha : 0 < a) (m : ℕ) :
    ((m:ℝ)+1)*radialBeta a m = (1+a+(m+1))*radialBeta a (m+1) := by
  have hu : Continuous (fun x : ℝ => ((m:ℝ)+1)*(x^m*(1-x)^a)) := continuous_const (y := (m:ℝ)+1) |>.mul (radialBeta_continuous ha m)
  have hv : Continuous (fun x : ℝ => (1+a+((m:ℝ)+1))*(x^(m+1)*(1-x)^a)) := continuous_const (y := 1+a+((m:ℝ)+1)) |>.mul (radialBeta_continuous ha (m+1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun x hx => radialBeta_derivative ha m (Set.uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1) ▸ hx : x ∈ Set.Icc 0 1).2)
    ((hu.sub hv).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [one_pow,sub_self,Real.zero_rpow (by positivity : a+1 ≠ 0),
    zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,sub_eq_zero] at h
  exact h

theorem radialBeta_scaled (ha : 0 < a) (m : ℕ) :
    radialBeta a m * (ascPochhammer ℝ (m+1)).eval (1+a) = m.factorial := by
  induction m with
  | zero =>
    rw [radialBeta_zero ha,ascPochhammer_succ_eval]
    simp only [ascPochhammer_zero,eval_one,Nat.cast_zero,add_zero,one_mul,Nat.factorial_zero,
      Nat.cast_one]
    rw [add_comm 1,div_mul_cancel₀ _ (by positivity)]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, Nat.cast_succ, ← mul_assoc, mul_right_comm,
      mul_comm _ (1+a+((m:ℝ)+1)), ← radialBeta_step ha, mul_assoc, ih,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

theorem radialBeta_moment (A : Operator k) (m : ℕ) :
    (radialBeta ((k:ℝ)⁻¹) m : ℂ) * PowerSeries.coeff (m+1) A.branchSeries =
      A.moment (m+1) / ((m:ℂ)+1) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.pos
  have h := radialBeta_scaled (a:=(k:ℝ)⁻¹) (by positivity) m
  have hp := ascPochhammer_pos (m+1) (1+(k:ℝ)⁻¹) (by positivity)
  have e (n : ℕ) (x : ℝ) : Complex.ofReal ((ascPochhammer ℝ n).eval x) =
      (ascPochhammer ℂ n).eval (x:ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, Complex.ofReal_mul, ih, ascPochhammer_succ_eval,
        Complex.ofReal_add, Complex.ofReal_natCast]
  rw [← eq_div_iff hp.ne'] at h
  rw [h,Complex.ofReal_div,e,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_natCast,moment_formula,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero m))]
  ring

end HeunSpectralTrees.Operator
