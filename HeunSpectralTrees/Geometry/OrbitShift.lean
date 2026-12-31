module

public import HeunSpectralTrees.Geometry.PowerMean
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Boundary formulas for translating one period of a function -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
variable {F : ℝ → ℂ}

def slidingMean (F : ℝ → ℂ) (u : ℝ) := ∫ t in (0:ℝ)..1, F (t+u)

def slidingMoment (F : ℝ → ℂ) (u : ℝ) := ∫ t in (0:ℝ)..1, (t:ℂ) * F (t+u)

theorem slidingMean_deriv (hF : Continuous F) :
    HasDerivAt (slidingMean F) (F 1-F 0) 0 := by
  let K := fun x : ℝ => ∫ t in (0:ℝ)..x, F t
  have hK (x : ℝ) : HasDerivAt K (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have h : slidingMean F = fun u => K (1+u)-K u := by
    funext u
    rw [slidingMean,intervalIntegral.integral_comp_add_right,zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 u) (hF.intervalIntegrable u (1+u)))
  rw [h]
  have h₁ := (hK (1+0)).scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add 1)
  simpa only [one_smul,add_zero,Function.comp_def] using! h₁.sub (hK 0)

theorem slidingMoment_deriv (hF : Continuous F) :
    HasDerivAt (slidingMoment F) (F 1 - slidingMean F 0) 0 := by
  let G := fun x : ℝ => (x:ℂ)*F x
  have hG : Continuous G := Complex.continuous_ofReal.mul hF
  have h : slidingMoment F = fun u => slidingMean G u - (u:ℂ)*slidingMean F u := by
    funext u
    have h₁ : Continuous (fun x : ℝ => F (x+u)) := hF.comp (continuous_id.add continuous_const)
    have h₂ : Continuous (fun x : ℝ => G (x+u)) := hG.comp (continuous_id.add continuous_const)
    rw [slidingMean,slidingMean,← intervalIntegral.integral_const_mul,slidingMoment,
      ← intervalIntegral.integral_sub (h₂.intervalIntegrable _ _)
        ((h₁.intervalIntegrable _ _).const_mul _)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [G]
    rw [Complex.ofReal_add,add_mul,add_sub_cancel_right]
  rw [h]
  have he := (slidingMean_deriv hG).sub
    ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul (slidingMean_deriv hF))
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_zero,G,
    one_mul,zero_mul,sub_zero,add_zero,Pi.sub_apply,Pi.mul_apply] using! he

end HeunSpectralTrees.Geometry
