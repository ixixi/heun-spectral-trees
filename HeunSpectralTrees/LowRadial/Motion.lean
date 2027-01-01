module

public import HeunSpectralTrees.LowRadial.Bending
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # Divided differences for moving the branch points -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k d : ℕ} {c : Fin (d+1) → ℂ} {X : Fin (k+1) → ℂ} {z : ℂ}

theorem move_expansion (c : Fin (d+1) → ℂ) (z : ℂ) :
    move c z = z + ∑ i, c i * z^(i.val+1) := by
  rw [move,factorAtZero,mul_add,mul_one,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intros
  rw [pow_succ]
  ring

theorem move_sub (c : Fin (d+1) → ℂ) (x z : ℂ) :
    move c z - move c x = factorAtTip c x z * (z-x) := by
  rw [move_expansion,move_expansion,factorAtTip,add_mul,one_mul,Finset.sum_mul,
    add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub,mul_assoc,powerChord]
  simpa using congrArg (fun w => c i * w) (geom_sum₂_mul z x (i.val+1)).symm

theorem move_deriv (c : Fin (d+1) → ℂ) (z : ℂ) :
    HasDerivAt (move c) (speed c z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((hasDerivAt_pow (i.val+1) z).const_mul (c i)))
  rw [show move c = _ from funext (move_expansion c)]
  simpa [speed, mul_assoc] using! (hasDerivAt_id' z).add hd

theorem multiplier_pow (hk : 0 < k) (X : Fin (k+1) → ℂ) (c : Fin (d+1) → ℂ) (z : ℂ) :
    multiplier X c z ^ k = factorAtZero c z / ∏ j, factorAtTip c (X j) z := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [multiplier,mul_pow,← Finset.prod_pow]
  simp_rw [← cpow_nat_mul,mul_neg,mul_inv_cancel₀ h,cpow_neg,cpow_one,Finset.prod_inv_distrib]
  rw [div_eq_mul_inv]

theorem move_continuous (d : ℕ) :
    Continuous (fun p : (Fin (d+1) → ℂ) × ℂ => move p.1 p.2) := by
  unfold move factorAtZero
  fun_prop

theorem speed_continuous (d : ℕ) :
    Continuous (fun p : (Fin (d+1) → ℂ) × ℂ => speed p.1 p.2) := by
  unfold speed
  fun_prop

@[simp] theorem zero_move (z : ℂ) : move (0 : Fin (d+1) → ℂ) z = z := by
  simp [move,factorAtZero]

@[simp] theorem zero_multiplier (X : Fin (k+1) → ℂ) (z : ℂ) :
    multiplier X (0 : Fin (d+1) → ℂ) z = 1 := by
  simp [multiplier,factorAtZero,factorAtTip]

@[simp] theorem zero_change (X : Fin (k+1) → ℂ) (z : ℂ) :
    densityChange X (0 : Fin (d+1) → ℂ) z = 1 := by
  simp [densityChange,speed]

end
end HeunSpectralTrees.LowRadial
