module

public import HeunSpectralTrees.Main.RaySector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The increasing trace of the circular Green kernel -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open Geometry Filter Set Topology Complex
open scoped Real
variable {k m n : ℕ}

def boundaryKernel (k : ℕ) (u : ℝ) : ℂ :=
  phase u * rayKernel k 0

theorem kernel_angle (k m : ℕ) :
    rayKernel k m =
      phase (2*m*(π/k) - (π+π/k)) / (2*(Real.sin (π+π/k):ℂ)) := by
  unfold rayKernel coneKernel phase
  rw [exp_ofReal_mul_I]
  push_cast
  ring

theorem kernel_at (k m : ℕ) : boundaryKernel k (2*m*(π/k)) = rayKernel k m := by
  rw [boundaryKernel,kernel_angle,kernel_angle,phase_sub,phase_sub]
  simp only [Nat.cast_zero,mul_zero,zero_mul,show phase 0 = 1 by simp [phase]]
  ring

theorem cone_period (hk : 0 < k) :
    coneExponent k * (2*π) = 2*(π+π/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold coneExponent
  field_simp

theorem kernel_jump (hk : 1 < k) :
    rayKernel k 0 - phase (coneExponent k * (2*π)) * rayKernel k 0 = -I := by
  have hs : (Real.sin (π+π/k):ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    rw [add_comm,Real.sin_add_pi]
    exact neg_ne_zero.mpr (gap_sin_pos hk).ne'
  rw [cone_period (by omega),kernel_angle,← mul_div_assoc (phase _),← phase_add]
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_sub,
    show 2*(π+π/k)+-(π+π/k) = π+π/k by ring,phase,exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  simp only [ofReal_neg]
  rw [← sub_div,div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hs)]
  ring

theorem cone_rotation_ne (hk : 1 < k) : phase (coneExponent k * (2*π)) ≠ 1 := by
  intro h
  have h' := kernel_jump hk
  rw [h,one_mul,sub_self] at h'
  exact (neg_ne_zero.mpr I_ne_zero) h'.symm

theorem kernel_reverse (hk : 0 < k) (hm : m ≤ k+1) {u : ℝ}
    (hu : coneExponent k * u = 2*m*(π/k)) :
    coneExponent k * (2*π-u) = 2*(k+1-m:ℕ)*(π/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [mul_sub,hu,cone_period hk,Nat.cast_sub hm]
  push_cast
  field_simp

end HeunSpectralTrees.Energy
