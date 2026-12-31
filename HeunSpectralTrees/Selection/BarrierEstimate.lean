module

public import HeunSpectralTrees.Selection.BarrierRadial
public import HeunSpectralTrees.Geometry.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Density bounds on the two portions of the trial ray
-/

@[expose] public section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {d : ℂ} {c r : ℝ}

theorem radial_density_inner (hk : 0 < k) (hd : ‖d‖ = 1)
    (hr : 0 < r) (hc : 0 < c) (hsep : ∀ j, 2*c ≤ ‖d - unitDirection (ξ j)‖)
    (hξ : ∃ j, ‖ξ j‖ = 1) :
    density k (rootPolynomial ξ) 0 ((r:ℂ)*d) ≤
      ((c^(k+1)) ^ (1/(k:ℝ)))⁻¹ * r^(1/(k:ℝ)-1) := by
  have hh := radial_product hd hr.le hc hsep hξ
  rw [density,sub_zero,norm_div,radial_norm hd hr.le]
  refine (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hr.le (by positivity) hh) (by positivity)).trans_eq ?_
  rw [Real.div_rpow hr.le (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hr.le,mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),
    Real.rpow_one,Real.rpow_sub_one hr.ne']
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem radial_density_outer (hk : 0 < k) (hd : ‖d‖ = 1)
    (hr : 2 ≤ r) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    density k (rootPolynomial ξ) 0 ((r:ℂ)*d) ≤ 1/(r-1) + 1/(r-1)^2 := by
  have hr' : 0 < r-1 := by linarith
  have hr₀ : 0 < r := by linarith
  have hh : (r-1)^(k+1) ≤ ‖(rootPolynomial ξ).eval ((r:ℂ)*d)‖ := by
    rw [eval_rootPolynomial,norm_prod,← show ∏ _j : Fin (k+1), (r-1) = (r-1)^(k+1) by simp]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ hr'.le)
    intro i _
    have h := norm_sub_norm_le ((r:ℂ)*d) (ξ i)
    rw [radial_norm hd hr₀.le] at h
    exact (sub_le_sub_left (hξ i) _).trans h
  rw [density,sub_zero,norm_div,radial_norm hd hr₀.le]
  refine (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hr₀.le (by positivity) hh) (by positivity)).trans ?_
  rw [pow_succ',← div_div,Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hr'.le,mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),
    Real.rpow_one]
  have h : (r/(r-1)) ^ (1/(k:ℝ)) ≤ r/(r-1) := by
    have h₁ : 1 ≤ r/(r-1) := (le_div_iff₀ hr').mpr (by linarith)
    exact Real.rpow_le_self_of_one_le h₁ (div_le_one_of_le₀
      (show (1:ℝ) ≤ k by exact_mod_cast hk) (by positivity))
  refine (div_le_div_of_nonneg_right h hr'.le).trans_eq ?_
  field_simp
  ring

end HeunSpectralTrees.Selection
