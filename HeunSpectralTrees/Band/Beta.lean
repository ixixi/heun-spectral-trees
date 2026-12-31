module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The beta factors in the polynomial expansion of the band symbol -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial

variable {k : ℕ}

def betaWeight (k j p : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^(k*j) * (1-x^k)^p

theorem beta_zero (k j : ℕ) :
    betaWeight k j 0 = 1 / ((k:ℝ)*j + 1) := by
  simp only [betaWeight, pow_zero, mul_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul]

theorem beta_derivative (hk : 0 < k) (j p : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y^(k*j+1) * (1-y^k)^(p+1))
      (((k:ℝ)*j+1) * (x^(k*j) * (1-x^k)^(p+1)) -
        ((p:ℝ)+1)*k * (x^(k*(j+1)) * (1-x^k)^p)) x := by
  have h := (hasDerivAt_pow (k*j+1) x).mul
    (((hasDerivAt_pow k x).const_sub (1:ℝ)).pow (p+1))
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
  rw [show k*(j+1) = (k*j+1)+(k-1) by rw [Nat.mul_succ]; omega, pow_add]
  ring

theorem beta_step (hk : 0 < k) (j p : ℕ) :
    ((k:ℝ)⁻¹ + j) * betaWeight k j (p+1) = ((p:ℝ)+1) * betaWeight k (j+1) p := by
  have hu : Continuous (fun x : ℝ => ((k:ℝ)*j+1) * (x^(k*j) * (1-x^k)^(p+1))) := by
    fun_prop
  have hv : Continuous (fun x : ℝ => ((p:ℝ)+1)*k * (x^(k*(j+1)) * (1-x^k)^p)) := by
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => beta_derivative hk j p x) ((hu.sub hv).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul,
    sub_eq_zero] at h
  have hn : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, mul_add, mul_inv_cancel₀ hn, add_comm 1, ← mul_assoc,
    mul_comm (k:ℝ) ((p:ℝ)+1)]
  exact h

theorem beta_scaled (hk : 0 < k) (j p : ℕ) :
    betaWeight k j p * (ascPochhammer ℝ (j+p)).eval ((k:ℝ)⁻¹ + 1) =
      (ascPochhammer ℝ j).eval ((k:ℝ)⁻¹) * p.factorial := by
  let a := (k:ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  induction p generalizing j with
  | zero =>
    have h : a * (ascPochhammer ℝ j).eval (a+1) = (ascPochhammer ℝ j).eval a * (a+j) := by
      have he := ascPochhammer_succ_eval j a
      rwa [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one] at he
    rw [beta_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity : (k:ℝ)*j+1 ≠ 0),
      mul_comm _ ((k:ℝ)*j+1)]
    apply mul_left_cancel₀ ha.ne'
    rw [h]
    have he : a*((k:ℝ)*j+1) = a+j := by
      rw [mul_add, ← mul_assoc, show a * k = 1 from inv_mul_cancel₀
        (Nat.cast_ne_zero.mpr hk.ne'), one_mul, mul_one, add_comm]
    rw [← mul_assoc, he, mul_comm]
  | succ p ih =>
    have hp : 0 < a + j := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc, beta_step hk, mul_assoc, show j + (p+1) = j+1+p by omega, ih,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    unfold a
    ring

theorem choose_neg_factorial (a : ℂ) (j : ℕ) :
    Ring.choose (-a) j * j.factorial = (-1 : ℂ)^j * (ascPochhammer ℂ j).eval a := by
  rw [Ring.choose_neg', ← Int.cast_negOnePow_natCast, ← zsmul_eq_mul]
  rw [mul_comm _ (j.factorial:ℂ), ← nsmul_eq_mul, smul_comm,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, ascPochhammer_smeval_eq_eval, Units.smul_def]

theorem beta_choose (hk : 0 < k) {m j : ℕ} (hj : j ≤ m) :
    (ascPochhammer ℂ m).eval ((k:ℂ)⁻¹ + 1) *
        (((m.choose j : ℂ) * (-1:ℂ)^j) * betaWeight k j (m-j)) =
      (m.factorial : ℂ) * Ring.choose (-(k:ℂ)⁻¹) j := by
  have hb := congrArg Complex.ofReal (beta_scaled hk j (m-j))
  simp only [Nat.add_sub_of_le hj, Complex.ofReal_mul, Complex.ofReal_natCast,
    show ∀ (n:ℕ) (x:ℝ), Complex.ofReal ((ascPochhammer ℝ n).eval x) =
      (ascPochhammer ℂ n).eval (x:ℂ) from fun n x => by
        induction n with
        | zero => simp
        | succ n ih => rw [ascPochhammer_succ_eval, Complex.ofReal_mul, ih, ascPochhammer_succ_eval,
            Complex.ofReal_add, Complex.ofReal_natCast],
    Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one] at hb
  rw [← Nat.choose_mul_factorial_mul_factorial hj, Nat.cast_mul, Nat.cast_mul]
  calc
    _ = (m.choose j : ℂ) * (-1:ℂ)^j * (↑(betaWeight k j (m-j)) *
        (ascPochhammer ℂ m).eval ((k:ℂ)⁻¹ + 1)) := by ring
    _ = _ := by
      rw [hb, show ∀ (u v w x : ℂ), u*v*w*x = u*w*(x*v) by intros; ring,
        choose_neg_factorial]
      ring

end HeunSpectralTrees.Operator
