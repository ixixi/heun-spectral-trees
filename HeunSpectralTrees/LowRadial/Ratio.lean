module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import HeunSpectralTrees.LowRadial.Leading
public import HeunSpectralTrees.LowRadial.FixedMotion
public import HeunSpectralTrees.LowRadial.Propagate
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # Replacing the common period scale by the first tip -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k : ℕ} {x : Fin (k+1) → ℂ} {a : Fin (k+1) → Arm}

def gauge (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (c : Fin (k+1) → ℂ) :=
  move c 1 / periodMap x a k c 0

def coordinates (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) :=
  (gauge x a) • (periodMap x a k)

theorem period_zero (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (d : ℕ) :
    periodMap x a d 0 = fun j => (a j).moment 0 := by
  ext j
  exact transport_zero x (a j) 0 d

theorem gauge_c1 (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0) :
    ContDiffAt ℂ 1 (gauge x a) 0 := by
  refine ContDiffAt.div ?_ (contDiffAt_pi.mp (period_c1 x a k) 0) ?_
  · unfold move factorAtZero
    fun_prop
  · rwa [period_zero]

theorem coordinates_c1 (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0) :
    ContDiffAt ℂ 1 (coordinates x a) 0 :=
  (gauge_c1 x h0).smul (period_c1 x a k)

theorem coordinates_deriv (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0)
    (v : Fin (k+1) → ℂ) :
    fderiv ℂ (coordinates x a) 0 v =
      ((a 0).moment 0)⁻¹ • fderiv ℂ (periodMap x a k) 0 v +
      fderiv ℂ (gauge x a) 0 v • (fun j => (a j).moment 0) := by
  rw [coordinates,fderiv_smul (gauge_c1 x h0).differentiableAt_one
      (period_c1 x a k).differentiableAt_one,period_zero]
  have he : gauge x a 0 = ((a 0).moment 0)⁻¹ := by
    rw [gauge,zero_move,period_zero,one_div]
  rw [he]
  rfl

theorem scale_stationary (hk : 0 < k) (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) :
    fderiv ℂ (periodMap x a k) 0 (unitMode 0) = 0 := by
  rw [period_mode]
  ext j
  simp [eval_mode hk]

theorem gauge_scale (hk : 0 < k) (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0) :
    fderiv ℂ (gauge x a) 0 (unitMode 0) = ((a 0).moment 0)⁻¹ := by
  let v : Fin (k+1) → ℂ := unitMode 0
  have hd : HasDerivAt (fun u : ℂ => u • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
  have hg := (gauge_c1 x h0).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  have hp := (period_c1 x a k).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)
  rw [show fderiv ℂ (periodMap x a k) 0 v = 0 from scale_stationary hk x a] at hp
  have hu : HasDerivAt (fun u : ℂ => move (u • v) 1) 1 0 := by
    simpa [v,move_mode] using! (hasDerivAt_id' (0:ℂ)).const_add 1
  have he : periodMap x a k ((0:ℂ) • v) 0 ≠ 0 := by rwa [zero_smul,period_zero]
  have ht := hu.div (hasDerivAt_pi.mp hp 0) he
  apply hg.unique
  simpa [gauge,v,Function.comp_def,period_zero,div_eq_mul_inv,pow_two,h0] using! ht

theorem annihilate_periods (hk : 0 < k) (x : Fin (k+1) → ℂ) (h0 : (a 0).moment 0 ≠ 0)
    (L : (Fin (k+1) → ℂ) →L[ℂ] ℂ)
    (hL : ∀ v, L (fderiv ℂ (coordinates x a) 0 v) = 0) :
    L (fun j => (a j).moment 0) = 0 ∧
    ∀ v, L (fderiv ℂ (periodMap x a k) 0 v) = 0 := by
  have he := hL (unitMode 0)
  rw [coordinates_deriv x h0,scale_stationary hk,smul_zero,zero_add,gauge_scale hk x h0,
    map_smul,smul_eq_mul] at he
  have h := (mul_eq_zero.mp he).resolve_left (inv_ne_zero h0)
  refine ⟨h,fun v => ?_⟩
  have hv := hL v
  rw [coordinates_deriv x h0,map_add,map_smul,map_smul,h,smul_zero,add_zero,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero h0)

end
end HeunSpectralTrees.LowRadial
