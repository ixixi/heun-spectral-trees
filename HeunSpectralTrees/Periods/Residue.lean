module

public import HeunSpectralTrees.Periods.UniformRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The band contour integral

A simple pole, known to be unique in the closed disk, gives a Cauchy
integral after division by the corresponding linear factor.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Bornology Metric
open scoped Topology Real

theorem simple_pole_integral {p : ℂ[X]} {a : ℂ} {r : ℝ}
    (ha : ‖a‖ < r) (he : p.eval a = 0) (hd : p.derivative.eval a ≠ 0)
    (hu : ∀ z : ℂ, ‖z‖ ≤ r → p.eval z = 0 → z = a) :
    (∮ z in C(0, r), (p.eval z)⁻¹) = (2 * π * Complex.I : ℂ) * (p.derivative.eval a)⁻¹ := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from he)
  have hd' : p.derivative.eval a = q.eval a := by
    rw [hq, derivative_mul]
    simp
  have hn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) : q.eval z ≠ 0 := by
    rw [mem_closedBall, dist_zero_right] at hz
    intro h
    have hv := hu z hz (by rw [hq, eval_mul, h, mul_zero])
    exact hd (hd'.trans (hv ▸ h))
  have hc : DifferentiableOn ℂ (fun z : ℂ => (q.eval z)⁻¹) (closedBall 0 r) :=
    fun z hz => ((q.hasDerivAt z).differentiableAt.inv (hn z hz)).differentiableWithinAt
  have hw : a ∈ ball (0 : ℂ) r := by rwa [mem_ball, dist_zero_right]
  have hs := hc.circleIntegral_sub_inv_smul hw
  simp only [smul_eq_mul] at hs
  rw [hd', hq]
  simpa only [eval_mul, eval_sub, eval_X, eval_C, mul_inv] using hs

def bandDenominator (k : ℕ) (Q : ℂ[X]) (t τ : ℂ) : ℂ[X] :=
  C t * X + C (τ ^ k) * Q.reverse - 1

variable {k : ℕ} {Q : ℂ[X]} {r : ℝ} {w : ℂ × ℂ → ℂ} {t τ : ℂ}

theorem bandDenominator_eval (k : ℕ) (Q : ℂ[X]) (t τ z : ℂ) :
    (bandDenominator k Q t τ).eval z = t*z + τ^k * Q.reverse.eval z - 1 := by
  simp [bandDenominator]

theorem bandDenominator_derivative (k : ℕ) (Q : ℂ[X]) (t τ z : ℂ) :
    (bandDenominator k Q t τ).derivative.eval z =
    t + τ ^ k * Q.reverse.derivative.eval z := by
  rw [bandDenominator, map_sub, map_add, derivative_mul, derivative_mul, derivative_C, derivative_C]
  simp

theorem bandPole.contour (h : bandPole k Q r w t τ) :
    (∮ z in C(0, r), (t*z + τ^k * Q.reverse.eval z - 1)⁻¹) =
      (2 * π * Complex.I : ℂ) * (t + τ ^ k * Q.reverse.derivative.eval (w (t,τ)))⁻¹ := by
  simp_rw [← bandDenominator_eval, ← bandDenominator_derivative]
  apply simple_pole_integral h.2.1
  · rw [bandDenominator_eval, h.2.2.1, sub_add_cancel, sub_self]
  · rw [bandDenominator_derivative]
    exact h.2.2.2.1
  · intro z hz he
    rw [bandDenominator_eval, sub_eq_zero] at he
    exact h.2.2.2.2.2 z hz (eq_sub_iff_add_eq.mpr he)

end HeunSpectralTrees.Periods
