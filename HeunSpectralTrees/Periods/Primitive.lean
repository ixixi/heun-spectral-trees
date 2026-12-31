module

public import HeunSpectralTrees.Periods.DetourIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Values at the deck translates of a radial endpoint -/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology Real

variable {k : ℕ} {Q : ℂ[X]} {t s b v : ℂ} {F : ℂ → ℂ}

theorem primitive_radius (hb : b^k = 1) (hm : ‖b‖ = 1)
    (hd : DifferentiableOn ℂ (radialDensity k Q s) (ball 0 2))
    (hF : ∀ u : ℂ, ‖u‖ < 2 → HasDerivAt F (radialDensity k Q s u) u) :
    F b - F 0 = b * ∫ x in (0 : ℝ)..1, radialDensity k Q s x := by
  have hx (x : ℝ) (h : x ∈ uIcc (0 : ℝ) 1) : ‖(x : ℂ)‖ < 2 := by
    rw [uIcc_of_le zero_le_one] at h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.trans_lt (by norm_num)
  have hmap : MapsTo Complex.ofReal (uIcc (0 : ℝ) 1) (ball 0 2) := by
    intro x h
    rw [mem_ball, dist_zero_right]; exact hx x h
  have hi : IntervalIntegrable (fun x : ℝ => radialDensity k Q s x) volume 0 1 :=
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn hmap).intervalIntegrable
  have hh (x : ℝ) (h : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => F (b*u)) (b * radialDensity k Q s x) x := by
    have ha := hF (b*x) (by rw [norm_mul, hm, one_mul]; exact hx x h)
    have h' := (ha.comp (x : ℂ) ((hasDerivAt_id' (x : ℂ)).const_mul b)).comp_ofReal
    apply h'.congr_deriv
    simp only [radialDensity, mul_pow, hb, mul_one, mul_comm]
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh (hi.const_mul b)]
  simp

theorem primitive_difference (hb : b^k = 1) (hm : ‖b‖ = 1)
    (hd : DifferentiableOn ℂ (radialDensity k Q s) (ball 0 2))
    (hF : ∀ u : ℂ, ‖u‖ < 2 → HasDerivAt F (radialDensity k Q s u) u) :
    F 1 - F b = (1-b) * ∫ x in (0 : ℝ)..1, radialDensity k Q s x := by
  have h := primitive_radius (one_pow k) norm_one hd hF
  have h' := primitive_radius hb hm hd hF
  rw [sub_mul, ← h', ← h]
  abel

theorem transported_value {R : ℝ} {z : ℝ → ℂ} (hR : 0 < R)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ‖invGap t z x‖ ≤ R)
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, z x - t ≠ 0)
    (hs : s ∈ ball t (1/(2*R))) (k : ℕ) (b : ℂ) (y : ℝ → ℂ) :
    transportedPeriod k b t z y s = (k : ℂ)⁻¹ / (1-b) *
      ∫ x, pathDensity s z (shiftedLift k t s z y) x ∂pathMeasure := by
  unfold transportedPeriod transportIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [show Ioo (0 : ℝ) 1 ∈ ae pathMeasure from ae_restrict_mem measurableSet_Ioo]
    with x hx
  have h₀ := Complex.slitPlane_ne_zero (transport_slit hR (ball_subset_closedBall hs) (hb x hx))
  simpa only [rising_zero,pow_zero,one_mul] using shifted_term k 0 y (hn x hx) (s := s) h₀

end HeunSpectralTrees.Periods
