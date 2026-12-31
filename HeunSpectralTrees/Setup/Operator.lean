module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! # Polynomial Heun operators of Fuchs index one -/

@[expose] public noncomputable section
namespace HeunSpectralTrees

open Polynomial

/-- Only the entries with index in [1,k] contribute to the equation. -/
structure Operator (k : ℕ) where
  Q : ℕ → ℂ[X]
  pos : 0 < k
  degree_le : ∀ j ∈ Finset.Icc 1 k, (Q j).natDegree ≤ j + 1
  degree_top : (Q k).natDegree = k + 1
  monic : (Q k).Monic

namespace Operator

variable {k : ℕ} (A : Operator k)

def lambda (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 k, (A.Q j).coeff (j + 1) * n.descFactorial j

def differential (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.Icc 1 k, A.Q j * derivative^[j] p

/-- On polynomials the formula makes sense for every n. Its spectral use requires λₙ ≠ 0. -/
def action (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  X * p - (A.lambda n)⁻¹ • A.differential p

/-- Column j lists the coefficients through order n of the image of X^j. -/
def matrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => (A.action n (X ^ (j : ℕ))).coeff i

theorem top_coeff : (A.Q k).coeff (k+1) = 1 := by
  rw [← A.degree_top, coeff_natDegree, A.monic.leadingCoeff]

theorem differential_natDegree_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (A.differential p).natDegree ≤ n + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  by_cases hn : j ≤ n
  · apply natDegree_mul_le.trans
    have hq := A.degree_le j hj
    have hd := p.natDegree_iterate_derivative j
    omega
  · rw [iterate_derivative_eq_zero (show p.natDegree < j by omega), mul_zero, natDegree_zero]
    exact Nat.zero_le _

theorem differential_coeff_succ {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (A.differential p).coeff (n+1) = A.lambda n * p.coeff n := by
  rw [differential, lambda, finsetSum_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : j ≤ n
  · have hd := (p.natDegree_iterate_derivative j).trans (Nat.sub_le_sub_right hp j)
    have hc := coeff_mul_add_eq_of_natDegree_le (A.degree_le j hj) hd
    rw [show j + 1 + (n - j) = n+1 by omega] at hc
    rw [hc, coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul, mul_assoc]
  · rw [iterate_derivative_eq_zero (show p.natDegree < j by omega), mul_zero, coeff_zero,
      Nat.descFactorial_of_lt (by omega : n < j), Nat.cast_zero, mul_zero, zero_mul]

theorem action_natDegree_le {n : ℕ} {p : ℂ[X]} (hn : A.lambda n ≠ 0)
    (hp : p.natDegree ≤ n) : (A.action n p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [action, coeff_sub, coeff_smul, smul_eq_mul]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h|h
  · rw [← h, coeff_X_mul, A.differential_coeff_succ hp, inv_mul_cancel_left₀ hn, sub_self]
  · have hx := (natDegree_mul_le (p := (X : ℂ[X])) (q := p))
    rw [natDegree_X] at hx
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (X * p).natDegree < m),
      coeff_eq_zero_of_natDegree_lt ((A.differential_natDegree_le hp).trans_lt h), mul_zero,
      sub_zero]

theorem action_eq_iff {n : ℕ} (hn : A.lambda n ≠ 0) (p : ℂ[X]) (t : ℂ) :
    A.action n p = t • p ↔ A.differential p = A.lambda n • ((X - C t) * p) := by
  rw [action, sub_mul, ← smul_eq_C_mul, ← inv_smul_eq_iff₀ hn, sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm]

end Operator
end HeunSpectralTrees
