module

public import HeunSpectralTrees.Band.Entries
public import Mathlib.Algebra.Polynomial.Laurent

/-! # Laurent coefficients and the matrix-power recursion -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial

variable {k : ℕ} (A : Operator k)

/-- Coefficient of w^(-d) in w^(-1) - τ^k w^k Q(1/w). -/
def symbolEntry (τ : ℂ) (d : ℤ) : ℂ :=
  (if d = 1 then 1 else 0) - coeffZ (A.Q k) (d + k) * τ^k

def symbol (τ : ℂ) : LaurentPolynomial ℂ :=
  ∑ d ∈ shifts k, AddMonoidAlgebra.single (-d) (A.symbolEntry τ d)

theorem symbolEntry_off_band (τ : ℂ) {d : ℤ} (h : d ∉ shifts k) :
    A.symbolEntry τ d = 0 := by
  rw [shifts, Finset.mem_Icc] at h
  rw [symbolEntry, ite_eq_right (show d ≠ 1 by omega), coeffZ]
  have ht := A.degree_top
  split
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, sub_zero]
  · rw [zero_mul, sub_zero]

theorem symbol_coeff (τ : ℂ) (d : ℤ) :
    (A.symbol τ).coeff (-d) = A.symbolEntry τ d := by
  rw [symbol, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single d]
  · simp [-LaurentPolynomial.single_eq_C_mul_T]
  · intro e _ he
    simp [-LaurentPolynomial.single_eq_C_mul_T, he]
  · intro hd
    simp [A.symbolEntry_off_band τ hd]

theorem symbol_pow_coeff_succ (τ : ℂ) (m : ℕ) (d : ℤ) :
    (A.symbol τ ^ (m+1)).coeff (-d) =
      ∑ e ∈ shifts k, A.symbolEntry τ e * (A.symbol τ ^ m).coeff (-(d-e)) := by
  rw [pow_succ', symbol]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  rw [show -(-e) + -d = -(d-e) by omega]

theorem restriction_pow_apply {n : ℕ} (hn : A.lambda n ≠ 0) (m : ℕ)
    (p : degreeLT ℂ (n+1)) :
    ↑((A.restriction hn ^ m) p) = (A.action n)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, restriction_apply, ih, Function.iterate_succ_apply']

theorem matrix_pow_entry {n : ℕ} (hn : A.lambda n ≠ 0) (m : ℕ) (i j : Fin (n+1)) :
    (A.matrix n ^ m) i j = coeffZ ((A.action n)^[m] (X ^ (j : ℕ))) i.val := by
  rw [A.matrix_eq_toMatrix hn, LinearMap.toMatrix_pow, LinearMap.toMatrix_apply,
    degreeLT.basis_repr, restriction_pow_apply, degreeLT.basis_val, coeffZ_natCast]

end HeunSpectralTrees.Operator
