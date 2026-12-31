module

public import HeunSpectralTrees.Periods.Rotated
public import HeunSpectralTrees.Periods.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rotation on the cover and on transported parameter germs -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set

variable {k : ℕ} {b t : ℂ} {Q : ℂ[X]}

theorem rotation_cover (d : Q.natDegree = k+1) (h : b ≠ 0) {z y : ℂ}
    (he : Q.eval z * y^k = z-t) :
    (Q.scaleRoots b).eval (b*z) * (y/b)^k = b*z-b*t := by
  rw [scaleRoots_eval_mul,d,pow_succ,div_pow,← mul_sub,← he]
  field_simp

def omegaDensity (z y : ℝ → ℂ) (x : ℝ) := y x * deriv z x

theorem rotation_omega (h : b ≠ 0) (z y : ℝ → ℂ) (x : ℝ) :
    omegaDensity (fun u => b*z u) (fun u => y u/b) x = omegaDensity z y x := by
  rw [omegaDensity,omegaDensity,deriv_const_mul_field]
  field_simp

theorem rotation_eta (h : b ≠ 0) (t : ℂ) (z y : ℝ → ℂ) (x : ℝ) :
    pathDensity (b*t) (fun u => b*z u) (fun u => y u/b) x = pathDensity t z y x / b := by
  rw [pathDensity,pathDensity,deriv_const_mul_field,← mul_sub]
  by_cases hn : z x - t = 0
  · simp [hn]
  field_simp

theorem rotation_transport_factor (h : b ≠ 0) (t s : ℂ) (z : ℝ → ℂ) (x : ℝ) :
    shiftFactor (b*t) (b*s) (fun u => b*z u) x = shiftFactor t s z x := by
  rw [shiftFactor,shiftFactor,invGap,invGap,← div_eq_mul_inv,← div_eq_mul_inv,
    ← mul_sub,← mul_sub,mul_div_mul_left _ _ h]

theorem rotation_period (h : b ≠ 0) (a t s : ℂ) (z y : ℝ → ℂ) :
    transportIntegral a (b*t) (invGap (b*t) (fun u => b*z u))
        (pathDensity (b*t) (fun u => b*z u) (fun u => y u/b)) (b*s) =
      transportIntegral a t (invGap t z) (pathDensity t z y) s / b := by
  rw [transportIntegral,transportIntegral,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have hf := rotation_transport_factor h t s z x
  unfold shiftFactor at hf
  rw [transportTerm,transportTerm,transportFactor,transportFactor,hf,
    rotation_eta h,← mul_div_assoc]
  simp

end HeunSpectralTrees.Periods
