module

public import HeunSpectralTrees.Selection.BarrierEstimate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Integrating a trial ray with logarithmic accuracy
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set MeasureTheory
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {d : ℂ} {c R : ℝ}

def radialBound (k : ℕ) (c : ℝ) :=
  (∫ r in (0:ℝ)..2, ((c^(k+1)) ^ (1/(k:ℝ)))⁻¹ * r^(1/(k:ℝ)-1)) + 1

theorem radial_outer_cost (hR : 2 ≤ R) :
    IntervalIntegrable (fun r : ℝ ↦ 1/(r-1) + 1/(r-1)^2) volume 2 R ∧
    (∫ r in (2:ℝ)..R, 1/(r-1) + 1/(r-1)^2) ≤ Real.log R + 1 := by
  let f := fun r : ℝ ↦ 1/(r-1) + 1/(r-1)^2
  have hi : IntervalIntegrable f volume 2 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    intro r hr
    have hn : r-1 ≠ 0 := by linarith [hr.1]
    have h := (continuousAt_id (x := r)).sub (continuousAt_const (y := (1:ℝ)))
    exact ((continuousAt_const.div h hn).add
      (continuousAt_const.div (h.pow 2) (pow_ne_zero 2 hn))).continuousWithinAt
  have hd (r) (hr : r ∈ uIcc (2:ℝ) R) :
      HasDerivAt (fun x ↦ Real.log (x-1) - (x-1)⁻¹) (f r) r := by
    rw [uIcc_of_le hR] at hr
    have hn : r-1 ≠ 0 := by linarith [hr.1]
    have h := (hasDerivAt_id' r).sub_const 1
    have h' := (h.log hn).sub (h.inv hn)
    rw [neg_div,sub_neg_eq_add] at h'
    exact h'
  refine ⟨hi,?_⟩
  change (∫ r in (2:ℝ)..R, f r) ≤ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  norm_num
  have hh := Real.log_le_log (show 0 < R-1 by linarith) (show R-1 ≤ R by linarith)
  linarith [inv_pos.mpr (show 0 < R-1 by linarith)]

theorem radial_trial_cost (hk : 0 < k) (hd : ‖d‖ = 1)
    (hc : 0 < c) (hsep : ∀ j, 2*c ≤ ‖d - unitDirection (ξ j)‖)
    (hb : ∀ j, ‖ξ j‖ ≤ 1) (hξ : ∃ j, ‖ξ j‖ = 1) (hR : 2 ≤ R) :
    distanceTo k (rootPolynomial ξ) 0 0 {(R:ℂ)*d} ≤ radialBound k c + Real.log R := by
  let Q := rootPolynomial ξ
  let f := fun r : ℝ ↦ density k Q 0 ((r:ℂ)*d)
  have hf : Measurable f := by
    have hQ : Measurable (fun r : ℝ ↦ Q.eval ((r:ℂ)*d)) :=
      (Q.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).measurable
    unfold f density
    fun_prop
  have h₀ (r : ℝ) : 0 ≤ f r := density_nonneg _ _ _ _
  have hpow : IntervalIntegrable (fun r : ℝ ↦ r^(1/(k:ℝ)-1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [show (0:ℝ) < 1/k by positivity])
  obtain ⟨hi,hle⟩ := interval_comparison (by norm_num : (0:ℝ) ≤ 2) hf h₀
    (hpow.const_mul ((c^(k+1)) ^ (1/(k:ℝ)))⁻¹)
    (fun _ hr ↦ radial_density_inner hk hd hr.1 hc hsep hξ)
  obtain ⟨ho,ho'⟩ := radial_outer_cost hR
  obtain ⟨ho'',hle'⟩ := interval_comparison hR hf h₀ ho
    (fun _ hr ↦ radial_density_outer hk hd hr.1.le hb)
  have hdist := distanceTo_le_chord k Q 0 0 d hd (show 0 ≤ R by linarith)
    (by simp only [zero_add]; exact hi.trans ho'')
  simp only [zero_add] at hdist
  apply hdist.trans
  change (∫ r in (0:ℝ)..R, f r) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi ho'']
  unfold radialBound
  linarith

end HeunSpectralTrees.Selection
