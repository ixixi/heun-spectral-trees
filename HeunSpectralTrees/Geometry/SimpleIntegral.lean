module

public import HeunSpectralTrees.Geometry.TrialSegment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic term in the comparison integral -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
variable {s r c E D : ℝ}

theorem simple_integrable (hs : 0 < s) (hr : s ≤ r) (c E D : ℝ) :
    IntervalIntegrable (fun x : ℝ => 1 + E*s - c*x⁻¹ + D*s^2*x^(-(2:ℝ))) volume s r := by
  have hi := continuousOn_id.inv₀ (s := Icc s r) (fun _ hx => (hs.trans_le hx.1).ne')
  have hj : ContinuousOn (fun x : ℝ => x^(-(2:ℝ))) (Icc s r) := continuousOn_id.rpow_const
    (fun _ hx => Or.inl (hs.trans_le hx.1).ne')
  exact ((continuousOn_const.sub (continuousOn_const.mul hi)).add
    (continuousOn_const.mul hj)).intervalIntegrable_of_Icc hr

theorem simple_integral_bound (hs : 0 < s) (hr : s ≤ r) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    (∫ x in s..r, 1 + E*s - c*x⁻¹ + D*s^2*x^(-(2:ℝ))) ≤
      r-s - c*Real.log (1/s) + ((E*r+D)*s - c*Real.log r) := by
  have hr' := hs.trans_le hr
  have hi : IntervalIntegrable (fun x : ℝ => c*x⁻¹) volume s r :=
    ((continuousOn_id.inv₀ (s := Icc s r) (fun _ hx => (hs.trans_le hx.1).ne')).intervalIntegrable_of_Icc
      hr).const_mul c
  have hj : IntervalIntegrable (fun x : ℝ => D*s^2*x^(-(2:ℝ))) volume s r :=
    ((continuousOn_id.rpow_const (s := Icc s r) (fun _ hx =>
      Or.inl (hs.trans_le hx.1).ne')).intervalIntegrable_of_Icc hr).const_mul _
  have ht := integral_power_tail (by norm_num : (1:ℝ)<2) hs hr
  have hnorm : (1:ℝ)-2 = -1 := by norm_num
  rw [hnorm,Real.rpow_neg_one,show (2:ℝ)-1 = 1 by norm_num,div_one] at ht
  have hh : D*s^2*(∫ x in s..r, x^(-(2:ℝ))) ≤ D*s := by
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D*s^2)).trans_eq (by field_simp)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hi) hj,
    intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv_of_pos hs hr',Real.log_div hr'.ne' hs.ne',Real.log_div one_ne_zero hs.ne',
    Real.log_one]
  nlinarith [mul_nonneg hE (sq_nonneg s)]

end HeunSpectralTrees.Geometry
