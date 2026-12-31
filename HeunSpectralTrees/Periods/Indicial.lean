module

public import HeunSpectralTrees.Periods.Operator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The indicial polynomial at infinity

We evaluate the terminating sum by Pascal's rule and exclude every integral
exponent. The argument includes resonant differences between distinct roots.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods

open Polynomial Finset

theorem rising_succ_left (x : ℂ) (n : ℕ) :
    rising x (n + 1) = x * rising (x + 1) n := by
  simp [rising, ascPochhammer_succ_left, eval_comp]

private theorem pascal (k : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (k + 2), ((k + 1).choose j : ℂ) * f j) =
    (∑ j ∈ range (k + 1), (k.choose j : ℂ) * f j) +
    (∑ j ∈ range (k + 1), (k.choose j : ℂ) * f (j + 1)) := by
  have h := sum_range_succ' (fun j => (k.choose j : ℂ) * f j) (k + 1)
  rw [sum_range_succ (n := k + 1)] at h
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul] at h
  rw [sum_range_succ', h]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul]
  ring

/-- A binomial sum with complex Pochhammer factors. -/
def vandermondeSum (k : ℕ) (m x : ℂ) : ℂ :=
  ∑ r ∈ range (k + 1), (k.choose r : ℂ) *
    ((-1 : ℂ) ^ r * rising m r / rising x r)

private theorem vandermondeSum_succ (k : ℕ) (m x : ℂ) :
    vandermondeSum (k + 1) m x =
      vandermondeSum k m x - m / x * vandermondeSum k (m + 1) (x + 1) := by
  unfold vandermondeSum
  rw [pascal, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [rising_succ_left, rising_succ_left, pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The terminating Vandermonde evaluation, without gamma functions. -/
theorem vandermonde_eval (k : ℕ) (m x : ℂ) (hx : ∀ i : ℕ, x + i ≠ 0) :
    vandermondeSum k m x = rising (x - m) k / rising x k := by
  induction k generalizing m x with
  | zero => simp [vandermondeSum]
  | succ k ih =>
    have hx' : ∀ i : ℕ, x + 1 + i ≠ 0 := by
      intro i
      simpa [add_assoc, add_comm, add_left_comm] using hx (i + 1)
    rw [vandermondeSum_succ, ih m x hx, ih (m + 1) (x + 1) hx',
      add_sub_add_right_eq_sub, div_mul_div_comm, ← rising_succ_left,
      ← mul_div_mul_right (rising (x - m) k) (rising x k) (hx k),
      ← rising_succ, ← sub_div, rising_succ (x - m)]
    ring

/-- The expression obtained from the leading monomial of the differential
operator in (2.7), evaluated at the trial exponent m. -/
def indicial (k : ℕ) (m : ℂ) : ℂ :=
  ((k : ℂ) + 1) * vandermondeSum k m (alpha k)

theorem indicial_eval {k : ℕ} (hk : 2 ≤ k) (m : ℂ) :
    indicial k m = ((k : ℂ) + 1) * (rising (alpha k - m) k / rising (alpha k) k) := by
  unfold indicial
  apply congrArg
  refine vandermonde_eval k m _ ?_
  intro n h
  exact alpha_ne_neg_nat hk n (eq_neg_of_add_eq_zero_left ((add_comm ..).trans h))

theorem indicial_zero_iff {k : ℕ} (hk : 2 ≤ k) (m : ℂ) :
    indicial k m = 0 ↔ ∃ j < k, m = alpha k + j := by
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [indicial_eval hk, mul_eq_zero, or_iff_right hk1,
    div_eq_zero_iff, or_iff_left (rising_alpha_ne_zero hk k)]
  unfold rising
  rw [ascPochhammer_eval_eq_zero_iff]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [neg_sub, eq_sub_iff_add_eq, add_comm, eq_comm]

/-- Resonance does not create an integral indicial root. -/
theorem indicial_int_ne_zero {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    indicial k m ≠ 0 := by
  intro h
  obtain ⟨j, _, hj⟩ := (indicial_zero_iff hk m).mp h
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast show k ≠ 0 by omega
  have hv : (k : ℂ) * ((j : ℂ) + 1 - (m : ℂ)) = 1 := by
    rw [hj, alpha]
    field_simp
    ring
  have hd : (k : ℤ) ∣ 1 := ⟨(j : ℤ) + 1 - m, by exact_mod_cast hv.symm⟩
  have := Int.le_of_dvd (by decide : 0 < (1 : ℤ)) hd
  omega

end HeunSpectralTrees.Periods

