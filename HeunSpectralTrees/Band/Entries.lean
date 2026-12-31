module

public import HeunSpectralTrees.Setup.Spectrum
public import Mathlib.Data.Int.Interval

/-! # Exact finite-band recurrence, including the boundary columns -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Polynomial

/-- A polynomial coefficient, extended by zero to negative exponents. -/
def coeffZ (p : ℂ[X]) (i : ℤ) : ℂ := if 0 ≤ i then p.coeff i.toNat else 0

@[simp] theorem coeffZ_natCast (p : ℂ[X]) (i : ℕ) : coeffZ p i = p.coeff i := by
  simp [coeffZ]

theorem coeffZ_X_pow (m : ℕ) (i : ℤ) :
    coeffZ (X^m) i = if i = m then 1 else 0 := by
  rw [coeffZ, coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem coeffZ_smul (c : ℂ) (p : ℂ[X]) (i : ℤ) :
    coeffZ (c • p) i = c * coeffZ p i := by
  by_cases hi : 0 ≤ i <;> simp [coeffZ, hi, coeff_smul]

theorem coeffZ_add (p q : ℂ[X]) (i : ℤ) :
    coeffZ (p + q) i = coeffZ p i + coeffZ q i := by
  by_cases hi : 0 ≤ i <;> simp [coeffZ, hi]

theorem coeffZ_sub (p q : ℂ[X]) (i : ℤ) :
    coeffZ (p - q) i = coeffZ p i - coeffZ q i := by
  by_cases hi : 0 ≤ i <;> simp [coeffZ, hi]

theorem coeffZ_mul_X_pow (p : ℂ[X]) (m : ℕ) (i : ℤ) :
    coeffZ (p * X^m) i = coeffZ p (i - m) := by
  simp only [coeffZ, coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem coeffZ_derivative_term (p : ℂ[X]) (r j : ℕ) (i : ℤ) :
    coeffZ (p * derivative^[r] (X^j)) i =
      coeffZ p (i - j + r) * j.descFactorial r := by
  by_cases h : r ≤ j
  · rw [iterate_derivative_X_pow_eq_smul, mul_smul_comm, coeffZ_smul, coeffZ_mul_X_pow,
      show i - ↑(j-r) = i - j + r by omega, mul_comm]
  · have he : j.descFactorial r = 0 := Nat.descFactorial_of_lt (by omega)
    simp [iterate_derivative_X_pow_eq_smul, he, coeffZ]

namespace Operator
variable {k : ℕ} (A : Operator k)

def shifts (k : ℕ) : Finset ℤ := Finset.Icc (-(k : ℤ)) 1

def entry (n j : ℕ) (d : ℤ) : ℂ :=
  (if d = 1 then 1 else 0) - (A.lambda n)⁻¹ *
    ∑ r ∈ Finset.Icc 1 k, coeffZ (A.Q r) (d + r) * j.descFactorial r

theorem column (n j : ℕ) (i : ℤ) :
    coeffZ (A.action n (X^j)) i = A.entry n j (i - j) := by
  have sumCoeff (s : Finset ℕ) (p : ℕ → ℂ[X]) :
      coeffZ (∑ r ∈ s, p r) i = ∑ r ∈ s, coeffZ (p r) i := by
    by_cases hi : 0 ≤ i <;> simp [coeffZ, hi, finsetSum_coeff]
  have hx : i = ↑(j+1) ↔ i - j = 1 := by omega
  rw [action, coeffZ_sub, ← pow_succ', coeffZ_X_pow, if_congr hx rfl rfl,
    coeffZ_smul, differential, sumCoeff]
  simp only [entry, coeffZ_derivative_term]

theorem matrix_entry (n : ℕ) (i j : Fin (n+1)) :
    A.matrix n i j = A.entry n j ((i.val : ℤ) - j.val) := by
  rw [← column, coeffZ_natCast]
  rfl

theorem entry_off_band (n j : ℕ) {d : ℤ} (h : d ∉ shifts k) : A.entry n j d = 0 := by
  rw [shifts, Finset.mem_Icc] at h
  rw [entry, ite_eq_right (show d ≠ 1 by omega), Finset.sum_eq_zero, mul_zero, sub_zero]
  intro r hr
  have hle := (Finset.mem_Icc.mp hr).2
  have hq := A.degree_le r hr
  unfold coeffZ
  split
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact zero_mul _
  · exact zero_mul _

/-- Polynomial invariance deals with the upper boundary. Zero extension deals
with the lower boundary, so the same recurrence works for all integer targets. -/
theorem coeffZ_action (n : ℕ) (p : ℂ[X]) (i : ℤ) :
    coeffZ (A.action n p) i =
      ∑ d ∈ shifts k, A.entry n (i-d).toNat d * coeffZ p (i-d) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [← polynomialMap_apply, map_add, polynomialMap_apply, polynomialMap_apply, coeffZ_add,
      hp, hq]
    simp only [coeffZ_add, mul_add, Finset.sum_add_distrib]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, ← polynomialMap_apply, map_smul,
      polynomialMap_apply, coeffZ_smul, column, Finset.sum_eq_single (i - j)]
    · rw [coeffZ_smul, coeffZ_X_pow, ite_eq_left (by omega : i - (i - j) = j),
        show (i - (i - ↑j)).toNat = j by omega, mul_one, mul_comm]
    · intro d _ h
      rw [coeffZ_smul, coeffZ_X_pow, ite_eq_right (by omega : i - d ≠ j), mul_zero, mul_zero]
    · intro h
      rw [A.entry_off_band _ _ h, zero_mul]

end Operator
end HeunSpectralTrees
