module

public import HeunSpectralTrees.Band.Scaling
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! # Quantitative control of the normalized descending factorials -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k j n : ℕ} {R : ℝ}

theorem site_norm_le (hj : j ≤ n) (hn : 0 < n) : ‖(j : ℂ) / n‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ (by positivity),
    one_mul, Nat.cast_le]
  exact hj

theorem normalized_falling_le (hj : j ≤ n) (hn : 0 < n) (r : ℕ) :
    ‖(j.descFactorial r : ℂ) / (n : ℂ)^r‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (j.descFactorial_le_pow r).trans (Nat.pow_le_pow_left hj r)

theorem lower_falling_le (hj : j ≤ n) (hn : 0 < n) {r : ℕ} (hr : r < k) :
    (n : ℝ) * ‖(j.descFactorial r : ℂ) / (n : ℂ)^k‖ ≤ 1 := by
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast, ← mul_div_assoc,
    div_le_iff₀ (by positivity), one_mul]
  have h : n * j.descFactorial r ≤ n^k := by
    have h1 := Nat.mul_le_mul_left n
      ((j.descFactorial_le_pow r).trans (Nat.pow_le_pow_left hj r))
    rw [← pow_succ'] at h1
    exact h1.trans (Nat.pow_le_pow_right hn hr)
  exact_mod_cast h

theorem falling_error (hj : j ≤ n) (hn : 0 < n) (r : ℕ) :
    (n : ℝ) * ‖(j.descFactorial r : ℂ) / (n : ℂ)^r - ((j : ℂ) / n)^r‖ ≤ (r : ℝ)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    let x := (j : ℂ) / n
    let y := (j.descFactorial r : ℂ) / (n : ℂ)^r
    have h1 : ‖x * (y - x^r)‖ ≤ ‖y - x^r‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (site_norm_le hj hn)
    have h2 : ‖((r : ℂ) / n) * y‖ ≤ (r : ℝ) / n := by
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact mul_le_of_le_one_right (by positivity) (normalized_falling_le hj hn r)
    rw [falling_step, pow_succ']
    change (n : ℝ) * ‖(x - (r : ℂ) / n) * y - x * x^r‖ ≤ _
    rw [show (x - (r : ℂ) / n) * y - x * x^r = x * (y - x^r) - ((r : ℂ) / n) * y by ring]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
      (Nat.cast_nonneg n)).trans ?_
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Nat.cast_succ]
    refine (add_le_add ih le_rfl).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) r]

def rate (k : ℕ) (R : ℝ) :=
  R * ((((Finset.Icc 1 k).erase k).card : ℝ) + (k : ℝ)^2)

theorem combination_error (hk : 0 < k) (hj : j ≤ n) (hn : 0 < n)
    (f : ℕ → ℂ) (hf : ∀ r ∈ Finset.Icc 1 k, ‖f r‖ ≤ R) :
    (n : ℝ) * ‖(∑ r ∈ Finset.Icc 1 k, f r * j.descFactorial r) / (n : ℂ)^k -
        f k * ((j : ℂ) / n)^k‖ ≤ rate k R := by
  have ht : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  let s := (Finset.Icc 1 k).erase k
  let u := fun r => f r * ((j.descFactorial r : ℂ) / (n : ℂ)^k)
  have hu (r : ℕ) (hr : r ∈ s) : (n : ℝ) * ‖u r‖ ≤ R := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hr
    have hlt := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hne
    dsimp only [u]
    rw [norm_mul, mul_left_comm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (lower_falling_le hj hn hlt)).trans (hf r hm)
  have hs : (n : ℝ) * ‖∑ r ∈ s, u r‖ ≤ (s.card : ℝ) * R := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg n)).trans ?_
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hu)
  have hl : (n : ℝ) * ‖u k - f k * ((j : ℂ) / n)^k‖ ≤ R * (k : ℝ)^2 := by
    dsimp only [u]
    rw [← mul_sub, norm_mul, mul_left_comm]
    exact mul_le_mul (hf k ht) (falling_error hj hn k) (by positivity)
      ((norm_nonneg _).trans (hf k ht))
  rw [Finset.sum_div, ← Finset.sum_erase_add _ _ ht, add_sub_assoc]
  simp only [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg n)).trans ?_
  rw [mul_add, rate, mul_add, mul_comm R _]
  exact add_le_add hs hl

end HeunSpectralTrees.Operator
