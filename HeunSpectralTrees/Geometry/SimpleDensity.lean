module

public import HeunSpectralTrees.Geometry.TrialDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed term in the relative density at a simple root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ z a : ℂ} {C s : ℝ}

theorem simple_density_bound (hk : 0 < k) (hs : 0 < s) (b : ℂ) (hz : z ≠ ξ)
    (h : ‖(z-ξ)⁻¹ - (a*(s:ℂ))⁻¹‖ ≤ C) (h' : s/‖z-ξ‖ ≤ C) :
    relativeDensity k ξ (ξ+b) z ≤
      1 + C/k * ‖b‖ - ((b/a).re/k) * s⁻¹ + C^2/(2*k) * ‖b‖^2 * s^(-(2:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have h₁ : (b/a).re*s⁻¹ - (b/(z-ξ)).re ≤ ‖b‖*C := by
    have he : ((b/a)*(↑s:ℂ)⁻¹ - b/(z-ξ)).re = (b/a).re*s⁻¹ - (b/(z-ξ)).re := by
      rw [Complex.sub_re,Complex.mul_re,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero]
    rw [← he]
    apply (Complex.re_le_norm _).trans
    rw [norm_sub_rev,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_sub,← mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg b)
  have h₂ : ‖b/(z-ξ)‖^2 ≤ C^2*‖b‖^2 * s^(-(2:ℝ)) := by
    have he : ‖b/(z-ξ)‖ ≤ C*‖b‖/s := by
      rw [norm_div,le_div_iff₀ hs,div_mul_eq_mul_div,mul_div_assoc,mul_comm C]
      exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)
    have hu := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [div_pow,mul_pow] at hu
    rw [Real.rpow_neg hs.le,Real.rpow_two,← div_eq_mul_inv]
    exact hu
  apply (relative_density_linear hk b hz).trans
  apply add_le_add
  · field_simp at h₁ ⊢
    linarith
  · field_simp
    linarith

end HeunSpectralTrees.Geometry
