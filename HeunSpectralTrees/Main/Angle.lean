module

public import HeunSpectralTrees.Geometry.DirectionEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The cone power is injective on the outward half-plane -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Geometry
open scoped Real
variable {k : ℕ} {x y : ℂ}

theorem direction_mul (x y : ℂ) :
    unitDirection (x*y) = unitDirection x * unitDirection y := by
  simp only [unitDirection,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem direction_div (x y : ℂ) :
    unitDirection (x/y) = unitDirection x / unitDirection y := by
  simp only [unitDirection,norm_div,Complex.ofReal_div,div_div_div_comm]

theorem direction_ne_zero (h : x ≠ 0) : unitDirection x ≠ 0 :=
  div_ne_zero h (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

theorem direction_re_pos (h : 0 < x.re) : 0 < (unitDirection x).re := by
  have hn : x ≠ 0 := fun he => by rw [he,Complex.zero_re] at h; exact h.false
  rw [unitDirection,Complex.div_ofReal_re]
  exact div_pos h (norm_pos_iff.mpr hn)

theorem direction_cpow (h : x ≠ 0) (a : ℝ) :
    unitDirection (x^(a:ℂ)) = (unitDirection x)^(a:ℂ) := by
  have hp := norm_pos_iff.mpr h
  have hu : ‖unitDirection x‖ = 1 := by
    rw [unitDirection,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  have ha : (unitDirection x).arg = x.arg := by
    rw [unitDirection,div_eq_mul_inv,← Complex.ofReal_inv,Complex.arg_mul_real (inv_pos.mpr hp)]
  rw [Complex.cpow_ofReal (unitDirection x),hu,ha,Real.one_rpow,Complex.ofReal_one,one_mul]
  rw [unitDirection,Complex.norm_cpow_real,Complex.cpow_ofReal x]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne')

theorem undo_outer_power (hk : 1 < k) (hx : 0 ≤ x.re) :
    (x ^ (coneExponent k : ℂ)) ^ ((coneExponent k : ℂ)⁻¹) = x := by
  have hp := coneExponent_pos k
  have hu : coneExponent k ≤ 3/2 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold coneExponent
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hk']
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have h : |(Complex.log x * (coneExponent k : ℂ)).im| < π := by
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.log_im,mul_zero,
      zero_add,abs_mul,abs_of_pos hp]
    have he := mul_le_mul (Complex.abs_arg_le_pi_div_two_iff.mpr hx) hu hp.le
      (by positivity : (0:ℝ) ≤ π/2)
    linarith [Real.pi_pos]
  rw [← Complex.cpow_mul _ (abs_lt.mp h).1 (abs_lt.mp h).2.le,
    mul_inv_cancel₀ hn,Complex.cpow_one]

theorem direction_undo (hk : 1 < k) (hx : x ≠ 0) (h : 0 ≤ x.re) :
    (unitDirection (x ^ (coneExponent k : ℂ))) ^ ((coneExponent k : ℂ)⁻¹) =
      unitDirection x := by
  rw [direction_cpow hx,undo_outer_power hk]
  rw [unitDirection,Complex.div_ofReal_re]
  exact div_nonneg h (norm_nonneg _)

end HeunSpectralTrees.Operator
