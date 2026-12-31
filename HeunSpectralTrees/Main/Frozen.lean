module

public import HeunSpectralTrees.Band.Symbol
public import HeunSpectralTrees.Band.Trace
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Constant-band Toeplitz matrices and their normalized traces -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Polynomial

variable {k n : ℕ} (A : Operator k) (τ : ℂ)

def frozen (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => A.symbolEntry τ ((i.val : ℤ) - j.val)

def truncateSite (v : Fin (n+1) → ℂ) (i : ℤ) : ℂ :=
  if h : 0 ≤ i ∧ i ≤ (n : ℤ) then v ⟨i.toNat, by omega⟩ else 0

theorem truncateSite_apply (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    truncateSite v i.val = v i := by
  rw [truncateSite, dite_eq_left (by omega)]
  rfl

theorem frozen_row (i : Fin (n+1)) (v : Fin (n+1) → ℂ) :
    (∑ j, A.frozen τ n i j * v j) =
      ∑ d ∈ shifts k, A.symbolEntry τ d * truncateSite v (i.val - d : ℤ) := by
  have h (j : Fin (n+1)) : A.frozen τ n i j * v j =
      ∑ d ∈ shifts k, if (i.val : ℤ) - d = j.val then A.symbolEntry τ d * v j else 0 := by
    rw [Finset.sum_eq_single ((i.val : ℤ) - j.val)]
    · rw [ite_eq_left (by omega)]
      rfl
    · intro d _ hd; rw [ite_eq_right (by omega)]
    · intro hd
      rw [A.symbolEntry_off_band τ hd, zero_mul, ite_self]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [truncateSite]
  split
  next hd =>
    let j : Fin (n+1) := ⟨((i.val : ℤ)-d).toNat,by omega⟩
    have hj : (i.val : ℤ)-d = j.val := (Int.toNat_of_nonneg hd.1).symm
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [ite_eq_left hj]
    · intro j' _ hj'
      rw [ite_eq_right (by omega)]
  next hd =>
    rw [mul_zero]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [ite_eq_right (by omega)]

theorem frozen_power_interior (m : ℕ) (i j : Fin (n+1))
    (hl : m ≤ i.val) (hu : i.val + m*k ≤ n) :
    (A.frozen τ n ^ m) i j = (A.symbol τ ^ m).coeff (-((i.val : ℤ) - j.val)) := by
  induction m generalizing i with
  | zero =>
    have h : (0 : ℤ) = -((i.val : ℤ) - j.val) ↔ i = j := by omega
    simp only [pow_zero, Matrix.one_apply, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, frozen_row, symbol_pow_coeff_succ]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [shifts, Finset.mem_Icc] at hd
    rw [Nat.succ_mul] at hu
    have hs : 0 ≤ (i.val : ℤ) - d ∧ (i.val : ℤ) - d ≤ n := by omega
    let l : Fin (n+1) := ⟨((i.val : ℤ)-d).toNat,by omega⟩
    have he : (l.val : ℤ) = i.val - d := Int.toNat_of_nonneg hs.1
    rw [truncateSite, dite_eq_left hs]
    change A.symbolEntry τ d * ((A.frozen τ n ^ m) l j) = _
    rw [ih l (by omega) (by omega), he, show (i.val : ℤ)-d-j.val=i.val-j.val-d by omega]

def rowBound : ℝ := ∑ d ∈ shifts k, ‖A.symbolEntry τ d‖

theorem frozen_power_bound (m : ℕ) (i j : Fin (n+1)) :
    ‖(A.frozen τ n ^ m) i j‖ ≤ A.rowBound τ ^ m := by
  induction m generalizing i with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, frozen_row, pow_succ']
    have hpos : 0 ≤ A.rowBound τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine (norm_sum_le _ _).trans ?_
    unfold rowBound
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun d _ => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [truncateSite]
    split
    · exact ih _
    · rw [norm_zero]
      exact pow_nonneg hpos _

end HeunSpectralTrees.Operator
