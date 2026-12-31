module

public import HeunSpectralTrees.Geometry.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An analytic decomposition into a primitive and its residue -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {f : AnnularPair → ℂ} {p : AnnularPair} {α : ℝ}

theorem orbit_const_mul (α : ℝ) (c : ℂ) (f : AnnularPair → ℂ) (p : AnnularPair) :
    angularOrbit α (fun q => c * f q) p = fun t => c * angularOrbit α f p t := by
  funext t
  rw [angularOrbit,angularOrbit,mul_left_comm]

theorem power_dilation (hf : AnalyticAt ℂ f 0) (hα : 0 < α) (hα' : α < 1) :
    ∃ V : AnnularPair → ℂ, AnalyticAt ℂ V 0 ∧
      (∀ y, angularMean α f (0,y) = 0 → V (0,y) = 0) ∧
      ∀ᶠ p in 𝓝 (0:AnnularPair), HasDerivAt (weightedDilation α V p) (f p) 0 := by
  let c := angularRate/(phase (α*(2*π))-1)
  let V := fun p => c*angularMean α f p
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.mul (analytic_angularMean hf α)
  refine ⟨V,hV,fun y hy => by simp [V,hy],?_⟩
  filter_upwards [eventually_continuous_orbit hf α,hV.eventually_analyticAt] with p hp hv
  apply weightedDilation_deriv hv
  unfold V
  rw [orbit_const_mul]
  have h := (angularMean_deriv hp).const_mul c
  rw [← mul_assoc,show c * (phase (α*(2*π))-1) = angularRate from
    div_mul_cancel₀ _ (nonresonant hα hα')] at h
  exact h

theorem log_dilation (hf : AnalyticAt ℂ f 0) :
    ∃ V : AnnularPair → ℂ, AnalyticAt ℂ V 0 ∧
      (∀ y, angularMoment 1 f (0,y) = 0 → V (0,y) = 0) ∧
      ∀ᶠ p in 𝓝 (0:AnnularPair),
        HasDerivAt (weightedDilation 1 V p) (f p - angularMean 1 f p) 0 ∧
        HasDerivAt (weightedDilation 1 (angularMean 1 f) p) 0 0 := by
  let V := fun p => angularRate*angularMoment 1 f p
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.mul (analytic_angularMoment hf 1)
  refine ⟨V,hV,fun y hy => by simp [V,hy],?_⟩
  filter_upwards [eventually_continuous_orbit hf 1,hV.eventually_analyticAt,
    (analytic_angularMean hf 1).eventually_analyticAt] with p hp hv ha
  constructor
  · apply weightedDilation_deriv hv
    unfold V
    rw [orbit_const_mul]
    have h := (angularMoment_deriv hp).const_mul angularRate
    rw [one_mul,phase_full_turn,one_mul] at h
    exact h
  · apply weightedDilation_deriv ha
    have h := angularMean_deriv hp
    rw [one_mul,phase_full_turn,sub_self,zero_mul] at h
    rwa [mul_zero]

end HeunSpectralTrees.Geometry
