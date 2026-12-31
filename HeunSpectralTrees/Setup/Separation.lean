module

public import HeunSpectralTrees.Setup.Operator
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Separation from every lower degree

The bound depends only on the real parts of the highest allowed coefficients below order k.
It applies to a moving operator without a separate compactness argument.
-/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator
open Polynomial Filter

variable {k : ℕ} (A : Operator k)

/-- A difference of falling factorials, taken in the reals. -/
def gap (m n r : ℕ) : ℝ := (n.descFactorial r : ℝ) - m.descFactorial r

theorem gap_nonneg {m n : ℕ} (hm : m ≤ n) (r : ℕ) : 0 ≤ gap m n r := by
  apply sub_nonneg.mpr
  apply Nat.cast_le.mpr
  induction r with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right hm j) ih

theorem gap_step {m n : ℕ} (hm : m ≤ n) (j : ℕ) :
    (↑(n - j) : ℝ) * gap m n j ≤ gap m n (j+1) := by
  rw [gap, gap, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_mul, mul_sub]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le_sub_right hm j)) (by positivity)) _

theorem gap_increasing {m n j r : ℕ} (hm : m ≤ n) (hj : j ≤ r) (hr : r ≤ n) :
    gap m n j ≤ gap m n r := by
  induction r, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    have h : (1 : ℝ) ≤ ↑(n - l) := by exact_mod_cast (by omega : 1 ≤ n - l)
    exact (ih (by omega)).trans ((le_mul_of_one_le_left (gap_nonneg hm _) h).trans
      (gap_step hm l))

theorem gap_scale {m n j : ℕ} (hm : m ≤ n) (hj : j < k) (hk : k ≤ n) :
    (↑(n - k) : ℝ) * gap m n j ≤ gap m n k := by
  have h : (↑(n-k) : ℝ) ≤ ↑(n-j) := Nat.cast_le.mpr (by omega)
  exact (mul_le_mul_of_nonneg_right h (gap_nonneg hm _)).trans
    ((gap_step hm j).trans (gap_increasing hm hj hk))

theorem gap_pos {m n : ℕ} (hm : m < n) (hp : 0 < k) (hk : k ≤ n) :
    0 < gap m n k := by
  have h : 0 < gap m n 1 := by
    simp only [gap, Nat.descFactorial_one, sub_pos, Nat.cast_lt]
    exact hm
  exact h.trans_le (gap_increasing hm.le hp hk)

/-- A coefficient bound giving an explicit threshold for degree separation. -/
def separationCost : ℝ :=
  ∑ j ∈ (Finset.Icc 1 k).erase k, |((A.Q j).coeff (j+1)).re|

theorem lambda_re_sub (m n : ℕ) :
    (A.lambda n).re - (A.lambda m).re =
      (∑ j ∈ (Finset.Icc 1 k).erase k, ((A.Q j).coeff (j+1)).re * gap m n j)
      + gap m n k := by
  have hk : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨A.pos, le_rfl⟩
  simp only [lambda, Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_erase_add _ _ hk]
  simp only [A.top_coeff, Complex.one_re, one_mul, gap, mul_sub]

theorem lambda_re_lt {m n : ℕ} (hm : m < n) (hk : k ≤ n)
    (h : A.separationCost < ↑(n-k)) : (A.lambda m).re < (A.lambda n).re := by
  let s := (Finset.Icc 1 k).erase k
  let c := fun j => ((A.Q j).coeff (j+1)).re
  have hg := gap_pos hm A.pos hk
  have hb : (↑(n-k) : ℝ) * (∑ j ∈ s, -(c j * gap m n j)) ≤
      A.separationCost * gap m n k := by
    rw [Finset.mul_sum, separationCost, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hne, hjk⟩ := Finset.mem_erase.mp hj
    have hlt := lt_of_le_of_ne (Finset.mem_Icc.mp hjk).2 hne
    rw [← neg_mul, mul_left_comm]
    exact mul_le_mul (neg_le_abs _) (gap_scale hm.le hlt hk)
      (mul_nonneg (by positivity) (gap_nonneg hm.le _)) (abs_nonneg _)
  have hs : 0 ≤ A.separationCost := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsmall := lt_of_le_of_lt hb (mul_lt_mul_of_pos_right h hg)
  have hsum := lt_of_mul_lt_mul_left hsmall (hs.trans h.le)
  rw [Finset.sum_neg_distrib] at hsum
  rw [← sub_pos, lambda_re_sub]
  dsimp [s,c] at hsum
  linarith only [hsum]

theorem lambda_zero : A.lambda 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [Nat.descFactorial_of_lt (show 0 < j from (Finset.mem_Icc.mp hj).1), Nat.cast_zero,
    mul_zero]

theorem eventually_separated :
    ∀ᶠ n in atTop, A.lambda n ≠ 0 ∧ ∀ m < n, (A.lambda m).re < (A.lambda n).re := by
  obtain ⟨N,hN⟩ := exists_nat_gt A.separationCost
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have hsep : ∀ m < n, (A.lambda m).re < (A.lambda n).re :=
    fun m hm => A.lambda_re_lt hm (by omega) (hN.trans_le (Nat.cast_le.mpr (by omega)))
  have h0 := hsep 0 (A.pos.trans_le (by omega))
  rw [A.lambda_zero] at h0
  exact ⟨fun hz => (ne_of_lt h0) (congrArg Complex.re hz.symm), hsep⟩

end HeunSpectralTrees.Operator
