module

public import HeunSpectralTrees.Geometry.OrbitMean
public import HeunSpectralTrees.Geometry.OrbitShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating angular averages by shifting the origin -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {f : AnnularPair → ℂ} {α : ℝ} {p : AnnularPair}

theorem phase_full_turn : phase (2*π) = 1 := by
  rw [phase,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]

theorem rotatePair_zero (p : AnnularPair) : rotatePair p 0 = p := by
  simp [rotatePair,phase]

theorem rotatePair_one (p : AnnularPair) : rotatePair p 1 = p := by
  have hn : phase (-(2*π)) = 1 := by
    rw [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,← phase,phase_full_turn,inv_one]
  simp [rotatePair,hn,phase_full_turn]

theorem rotatePair_add (p : AnnularPair) (s t : ℝ) :
    rotatePair (rotatePair p s) t = rotatePair p (t+s) := by
  simp only [rotatePair,mul_add,neg_add,phase_add,mul_assoc]

theorem angularOrbit_add (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) (s t : ℝ) :
    phase (α*(2*π*s))*angularOrbit α f (rotatePair p s) t = angularOrbit α f p (t+s) := by
  rw [angularOrbit,angularOrbit,rotatePair_add,mul_add,mul_add,phase_add]
  ring

theorem angularMean_shift (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) :
    angularOrbit α (angularMean α f) p = slidingMean (angularOrbit α f p) := by
  funext s
  rw [angularOrbit,angularMean,slidingMean,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => angularOrbit_add α f p s t)

theorem angularMoment_shift (α : ℝ) (f : AnnularPair → ℂ) (p : AnnularPair) :
    angularOrbit α (angularMoment α f) p = slidingMoment (angularOrbit α f p) := by
  funext s
  rw [angularOrbit,angularMoment,slidingMoment,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => by rw [mul_left_comm,angularOrbit_add])

theorem angularMean_deriv (h : Continuous (angularOrbit α f p)) :
    HasDerivAt (angularOrbit α (angularMean α f) p) ((phase (α*(2*π))-1)*f p) 0 := by
  rw [angularMean_shift]
  have he : angularOrbit α f p 0 = f p := by simp [angularOrbit,rotatePair_zero,phase]
  have hu := slidingMean_deriv h
  rw [he,angularOrbit,mul_one,rotatePair_one,← sub_one_mul] at hu
  exact hu

theorem angularMoment_deriv (h : Continuous (angularOrbit α f p)) :
    HasDerivAt (angularOrbit α (angularMoment α f) p)
      (phase (α*(2*π))*f p - angularMean α f p) 0 := by
  rw [angularMoment_shift]
  have h₁ : slidingMean (angularOrbit α f p) 0 = angularMean α f p := by
    simp [slidingMean,angularMean]
  have hu := slidingMoment_deriv h
  rw [h₁,angularOrbit,mul_one,rotatePair_one] at hu
  exact hu

theorem eventually_continuous_orbit (hf : AnalyticAt ℂ f 0) (α : ℝ) :
    ∀ᶠ p in 𝓝 (0:AnnularPair), Continuous (angularOrbit α f p) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0:AnnularPair) hr] with p hp
  apply Continuous.mul (continuous_phase.comp (by fun_prop))
  apply continuous_iff_continuousAt.mpr
  intro s
  have hs : rotatePair p s ∈ ball (0:AnnularPair) r := by
    rw [mem_ball,dist_zero_right,rotatePair_norm,← dist_zero_right]
    exact hp
  exact (h _ hs).continuousAt.comp (continuous_rotatePair p).continuousAt

end HeunSpectralTrees.Geometry
