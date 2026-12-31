module

public import HeunSpectralTrees.Geometry.Phase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform estimate for the length of a translated radius -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real

theorem far_norm_error {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) (h : 2*c ≤ x) (θ : ℝ) :
    |‖(x:ℂ)*phase θ - c‖ - (x-c*cos θ)| ≤ 2*c^2/x := by
  let z := (x:ℂ)*phase θ - c
  let s := x-c*cos θ
  have hp : x/2 ≤ s := by
    unfold s
    linarith [mul_le_of_le_one_right hc (Real.cos_le_one θ)]
  have hs : 0 ≤ s := (half_pos hx).le.trans hp
  have he : ‖z‖^2 = s^2 + (c*sin θ)^2 := by
    unfold z s phase
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    linear_combination (x^2-c^2) * Real.sin_sq_add_cos_sq θ
  have h₁ : s ≤ ‖z‖ := by
    have hh := norm_nonneg z
    nlinarith [sq_nonneg (c*sin θ)]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),le_div_iff₀ hx]
  have h₂ : (c*sin θ)^2 ≤ c^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg c) (by nlinarith [Real.sin_sq_add_cos_sq θ])
  change (‖z‖-s)*x ≤ 2*c^2
  nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*(‖z‖+s) by linarith [norm_nonneg z])
    (sub_nonneg.mpr h₁)]

end HeunSpectralTrees.Geometry
