module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The differential operator for relative periods

The polynomial derivatives are algebraic. The derivatives of a branch are complex
derivatives. We keep their normalizations separate, in particular the factorial
from Taylor's theorem and the rising factorial from differentiating the kernel.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods

open Polynomial Finset
open scoped Nat

/-- The exponent of the differentiated integrand. -/
def alpha (k : ℕ) : ℂ := 1 - (k : ℂ)⁻¹

/-- The rising factorial in (2.7). -/
def rising (x : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval x

@[simp] theorem rising_zero (x : ℂ) : rising x 0 = 1 := by
  simp [rising]

theorem rising_succ (x : ℂ) (n : ℕ) : rising x (n + 1) = rising x n * (x + n) :=
  ascPochhammer_succ_eval n x

theorem alpha_ne_neg_nat {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : (m : ℂ) ≠ -alpha k := by
  intro hm
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have h : ((m : ℂ) + 1) * k = 1 := by
    rw [hm, alpha]
    field_simp
    ring
  have hn : (m + 1) * k = 1 := by exact_mod_cast h
  rw [Nat.add_mul, one_mul] at hn
  omega

theorem rising_alpha_ne_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : rising (alpha k) n ≠ 0 := by
  unfold rising
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨m, _, h⟩
  exact alpha_ne_neg_nat hk m h

/-- The differential operator in (2.7), evaluated on a function. -/
def pfOperator (k : ℕ) (Q : ℂ[X]) (F : ℂ → ℂ) (t : ℂ) : ℂ :=
  ∑ j ∈ range (k + 1),
    ((k : ℂ) + 1 - j) / ((j.factorial : ℂ) * rising (alpha k) (k - j)) *
      (derivative^[j] Q).eval t * iteratedDeriv (k - j) F t

/-- Multiplication by 60 gives exactly the four coefficients of (2.8). -/
theorem pfOperator_three (Q : ℂ[X]) (F : ℂ → ℂ) (t : ℂ) :
    60 * pfOperator 3 Q F t =
      81 * Q.eval t * iteratedDeriv 3 F t +
      162 * Q.derivative.eval t * iteratedDeriv 2 F t +
      90 * Q.derivative.derivative.eval t * deriv F t +
      10 * Q.derivative.derivative.derivative.eval t * F t := by
  norm_num [pfOperator, Finset.sum_range_succ, rising_succ, alpha,
    Nat.factorial, Function.iterate_succ_apply, iteratedDeriv_succ]
  ring

/-- Equality with Shapiro's published equation (25), including its constant term. -/
theorem quartic_iff (Q : ℂ[X]) (F : ℂ → ℂ) (t : ℂ) :
    pfOperator 3 Q F t = -1 / ((3 : ℂ) - 1) ↔
      81 * Q.eval t * iteratedDeriv 3 F t +
      162 * Q.derivative.eval t * iteratedDeriv 2 F t +
      90 * Q.derivative.derivative.eval t * deriv F t +
      10 * Q.derivative.derivative.derivative.eval t * F t + 30 = 0 := by
  rw [← pfOperator_three]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    linear_combination h / 60

/-- Taylor coefficients really use ordinary derivatives divided by factorials. -/
theorem iterDerivative_eval (Q : ℂ[X]) (t : ℂ) (j : ℕ) :
    (derivative^[j] Q).eval t = (j.factorial : ℂ) * (taylor t Q).coeff j := by
  rw [taylor_coeff, ← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

/-- The coefficient-weighted polynomial on the right of the telescoper. -/
private theorem weighted_eval {k : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ k + 1) (u : ℂ) :
    (∑ j ∈ range (k + 1), ((k : ℂ) + 1 - j) * P.coeff j * u ^ j) =
      ((k : ℂ) + 1) * P.eval u - u * P.derivative.eval u := by
  have hp : P.natDegree < k + 1 + 1 := by omega
  have hd : P.derivative.natDegree < k + 1 := by
    have := Polynomial.natDegree_derivative_le P
    omega
  have he : (∑ j ∈ range (k + 1 + 1), (j : ℂ) * P.coeff j * u ^ j) =
      u * P.derivative.eval u := by
    rw [sum_range_succ', eval_eq_sum_range' hd, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_derivative, Nat.cast_succ, pow_succ]
    ring
  rw [← he, eval_eq_sum_range' hp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ (n := k + 1)]
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_taylor {k : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree ≤ k + 1) (t z : ℂ) :
    (∑ j ∈ range (k + 1), ((k : ℂ) + 1 - j) * (taylor t Q).coeff j * (z - t) ^ j) =
      ((k : ℂ) + 1) * Q.eval z - (z - t) * Q.derivative.eval z := by
  have h : (taylor t Q).natDegree ≤ k + 1 := by simpa using hQ
  rw [weighted_eval h, taylor_eval, sub_add_cancel]
  simp [taylor_apply, derivative_comp]

end HeunSpectralTrees.Periods

