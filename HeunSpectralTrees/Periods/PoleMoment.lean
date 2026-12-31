module

public import HeunSpectralTrees.Periods.ContourSeries
public import HeunSpectralTrees.Main.Recovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exterior moment series as an integral of residues
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {r : ℝ} {w : ℂ × ℂ → ℂ} {t τ : ℂ}

theorem contour_coefficient_bound (hr : 0 < r) (p : ℂ[X]) (m : ℕ)
    (hb : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z / (t*z)‖ ≤ 1 / 2) :
    ‖(p ^ m).coeff m / t ^ (m+1)‖ ≤ (1 / 2 : ℝ) ^ m * ‖t‖⁻¹ := by
  have hn : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  apply (mul_le_mul_iff_right₀ Real.two_pi_pos).mp
  rw [← hn, ← norm_mul, ← contour_summand hr, hn]
  calc
    _ ≤ 2 * π * r * ((1 / 2 : ℝ) ^ m * (‖t‖ * r)⁻¹) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le (fun z hz => ?_)
      rw [mem_sphere, dist_zero_right] at hz
      rw [norm_mul, norm_pow, norm_inv, norm_mul, hz]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb _ hz) m) (by positivity)
    _ = _ := by rw [mul_inv]; field_simp

def ratioBound (k : ℕ) (Q : ℂ[X]) (r : ℝ) (t τ : ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = r → ‖(1 - C (τ ^ k) * Q.reverse).eval z / (t*z)‖ ≤ 1 / 2

theorem eventually_ratioBound (k : ℕ) (Q : ℂ[X]) (hr : 0 < r) :
    ∀ᶠ t in cobounded ℂ, ∀ τ : ℂ, ‖τ ^ k‖ ≤ 1 → ratioBound k Q r t τ := by
  have hc : Continuous (fun z => Q.reverse.eval z) :=
    continuous_iff_continuousAt.mpr fun z => (Q.reverse.hasDerivAt z).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [eventually_cobounded_le_norm (2*(1+B)/r),
    eventually_ne_cobounded 0] with t ht hn
  intro τ hτ z hz
  have h₁ := hB z (by rw [mem_sphere, dist_zero_right, hz])
  have h₂ := norm_sub_le (1 : ℂ) (τ ^ k * Q.reverse.eval z)
  rw [norm_one, norm_mul] at h₂
  have h₃ := (div_le_iff₀ hr).mp ht
  rw [norm_div, norm_mul, hz, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hn) hr),
    eval_sub, eval_one, eval_mul, eval_C]
  linarith [mul_le_mul_of_nonneg_right hτ (norm_nonneg (Q.reverse.eval z))]

theorem bandPole.hasSum (hr : 0 < r) (ht : t ≠ 0)
    (h : bandPole k Q r w t τ) (hb : ratioBound k Q r t τ) :
    HasSum (fun m : ℕ => ((1 - C (τ ^ k) * Q.reverse)^m).coeff m / t ^ (m+1))
      (t + τ ^ k * Q.reverse.derivative.eval (w (t,τ)))⁻¹ := by
  have hh := contour_sum_coefficients hr _ ht hb
  simp only [eval_sub, eval_one, eval_mul, eval_C,
    show ∀ z : ℂ, t*z - (1 - τ^k * Q.reverse.eval z) =
      t*z + τ^k * Q.reverse.eval z - 1 by intro; ring] at hh
  rwa [h.contour, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero] at hh

theorem norm_parameter (k : ℕ) {x : ℝ} (hx : x ∈ uIoc 0 1) :
    ‖(x : ℂ)^k‖ ≤ 1 := by
  rw [uIoc_of_le zero_le_one] at hx
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
  exact pow_le_one₀ hx.1.le hx.2

theorem moment_pole_integral (A : Operator k) (hr : 0 < r) (ht : t ≠ 0)
    (h : ∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k (A.Q k) r w t τ)
    (hb : ∀ τ : ℂ, ‖τ ^ k‖ ≤ 1 → ratioBound k (A.Q k) r t τ) :
    HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
      (∫ x in (0 : ℝ)..1, (t + (x : ℂ)^k * (A.Q k).reverse.derivative.eval (w (t,x)))⁻¹) := by
  simp only [Operator.moment, ← intervalIntegral.integral_div]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m _ => (1 / 2 : ℝ) ^ m * ‖t‖⁻¹) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
  · have hc := A.continuous_symbol_pow_coeff m 0
    rw [neg_zero] at hc
    exact (hc.div_const _).aestronglyMeasurable
  · refine Eventually.of_forall fun x hx => ?_
    rw [A.moment_integrand]
    exact contour_coefficient_bound hr _ m (hb x (norm_parameter k hx))
  · exact Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_right _
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun x hx => ?_
    have hx' := norm_parameter k hx
    simp_rw [A.moment_integrand]
    exact (h x (hx'.trans_lt (by norm_num))).hasSum hr ht (hb x hx')

theorem exterior_pole_formula (A : Operator k) :
    ∃ (w : ℂ × ℂ → ℂ) (r : ℝ), 0 < r ∧ ∀ᶠ t in cobounded ℂ,
      (∀ τ : ℂ, ‖τ ^ k‖ < 2 → bandPole k (A.Q k) r w t τ) ∧
      HasSum (fun m : ℕ => A.moment m / t ^ (m+1))
        (∫ x in (0 : ℝ)..1, (t + (x : ℂ)^k * (A.Q k).reverse.derivative.eval (w (t,x)))⁻¹) := by
  obtain ⟨v, R, hr', h⟩ := uniform_band_pole k A.monic
  refine ⟨v, R, hr', ?_⟩
  filter_upwards [h, eventually_ratioBound k (A.Q k) hr',
    eventually_ne_cobounded 0] with s hs hb hn
  exact ⟨hs, moment_pole_integral A hr' hn hs hb⟩

end HeunSpectralTrees.Periods
