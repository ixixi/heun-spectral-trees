module
public import HeunSpectralTrees.Phase.Moments
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Integer evaluation of the complex moments on the grid of denominator 600. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid
open Real Complex

def Q : ℕ := 600*10^14
def arg (i : ℕ) := 628318530717959*i
def angle (i : ℕ) := (arg i : ℝ)/Q
def frac (i : ℕ) := (i:ℝ)/600

theorem angle_range {i : ℕ} (hi : i ≤ 600) : |angle i| ≤ 7 ∧
    |2*π*frac i-angle i| ≤ 1/10^13 := by
  have h : (i:ℝ) ≤ 600 := by exact_mod_cast hi
  have hp := Nat.cast_nonneg (α := ℝ) i
  unfold angle frac Q arg
  rw [abs_le,abs_le]
  push_cast
  have hm := mul_le_mul_of_nonneg_right pi_gt_d20.le hp
  have hn := mul_le_mul_of_nonneg_right pi_lt_d20.le hp
  constructor <;> constructor <;> linarith only [h,hp,hm,hn]

def den (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => (n+1)*Q*den (n+1) m

def num (s n : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | m+1 => let z := num s (n+1) m
           ((Q*den (n+1) m : ℕ) + (s:ℤ)*z.2,-(s:ℤ)*z.1)

def embed (z : ℤ × ℤ) := (z.1:ℂ)+(z.2:ℂ)*I

theorem den_pos (n m : ℕ) : 0 < den n m := by
  induction m generalizing n with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) (ih _)

theorem eval_trunc (i n m : ℕ) :
    embed (num (arg i) n m) = (den n m:ℂ)*trunc (angle i) n m := by
  induction m generalizing n with
  | zero => simp [num,embed,trunc]
  | succ m ih =>
    have hq : (Q:ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by decide)
    have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have e : embed (num (arg i) n (m+1)) =
        (Q:ℂ)*(den (n+1) m:ℂ) - I*(arg i:ℂ)*embed (num (arg i) (n+1) m) := by
      rw [num]
      simp only [embed]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [e,ih,den,trunc]
    unfold angle
    push_cast
    field_simp

def D := den 1 32
def X (i : ℕ) := num (arg i) 1 32
def Y (i : ℕ) :=
  let m := num (arg i) 0 32
  let x := X i
  (33*m.1-x.1,33*m.2-x.2)

theorem D_pos : 0 < D := den_pos _ _

theorem X_eq (i : ℕ) : embed (X i)/(D:ℂ) = trunc (angle i) 1 32 := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  rw [X,eval_trunc,show (den 1 32:ℂ) = (D:ℂ) from rfl,mul_div_cancel_left₀ _ hd]

theorem Y_eq (i : ℕ) :
    embed (Y i)/(D:ℂ) = trunc (angle i) 0 32 - trunc (angle i) 1 32 := by
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  have hD : D = 33 * den 0 32 := by decide +kernel
  have e : embed (Y i) = 33*embed (num (arg i) 0 32) - embed (num (arg i) 1 32) := by
    simp only [Y,embed,X]
    push_cast
    ring
  have hD' : (D:ℂ) = 33*(den 0 32:ℂ) := by exact_mod_cast hD
  rw [e,sub_div,eval_trunc,← mul_assoc,← hD',mul_div_cancel_left₀ _ hd,
    ← X_eq]
  rfl

set_option maxRecDepth 4000 in
theorem error_small : errorBound 1 32 ≤ 1/10^8 ∧ errorBound 0 32 ≤ 1/10^8 := by
  norm_num [errorBound]

theorem X_le {i : ℕ} (hi : i ≤ 600) : ‖B₀ (frac i)-embed (X i)/(D:ℂ)‖ ≤ 1/10^8 := by
  rw [X_eq,← moment_one]
  exact (trunc_error (angle_range hi).1 (angle_range hi).2 1 32).trans error_small.1

theorem Y_le {i : ℕ} (hi : i ≤ 600) : ‖B₁ (frac i)-embed (Y i)/(D:ℂ)‖ ≤ 2/10^8 := by
  rw [Y_eq,show B₁ (frac i) = moment (frac i) 0 - moment (frac i) 1 by
    rw [moment_zero,moment_one,add_sub_cancel_left],sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ?_
  have e := trunc_error (angle_range hi).1 (angle_range hi).2
  exact (add_le_add ((e 0 32).trans error_small.2) ((e 1 32).trans error_small.1)).trans
    (by norm_num)

end HeunSpectralTrees.Phase.Grid
