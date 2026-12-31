module

public import HeunSpectralTrees.Geometry.Cancellation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial convexity on a collision annulus -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {γ : ℝ → ℂ} {t ξ z : ℂ} {s : ℝ}

theorem IsShortestRay.center_ratio_deriv (hγ : IsShortestRay k Q t γ) (hk : 0 < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hs : 0 < s) (hne : γ s ≠ ξ) :
    HasDerivAt (departureRatio ξ γ)
      (((k:ℂ)+1-m + ((t-ξ)/(γ s-t) -
        (γ s-ξ)*deriv (fun z => P.eval z) (γ s) / P.eval (γ s))) / k) s := by
  have hg := (hγ.differentiableAt hk hd hm hs).hasDerivAt
  have ha := (hγ.acceleration hk hd hm hs).hasDerivAt
  have hv := hγ.velocity_ne_zero hk hd hQ hm hs
  have ht := sub_ne_zero.mpr (hγ.regular hk hd hm hs).1
  have h₁ := (hg.sub_const ξ).fun_div ha hv
  have h₂ := ((hg.sub_const t).fun_div ha hv).unique (hγ.ratio_deriv hk hd hQ hm hs)
  have h₃ := factor_log_deriv h hne (hγ.regular hk hd hm hs).2
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₄ : ((deriv γ s * deriv γ s - (γ s-ξ) * deriv (deriv γ) s) / deriv γ s^2) =
      ((k:ℂ) + (γ s-ξ)/(γ s-t) -
        (γ s-ξ)*deriv (fun z => Q.eval z) (γ s) / Q.eval (γ s)) / k := by
    have hq := (hγ.regular hk hd hm hs).2
    linear_combination (norm := (field_simp; ring)) ((γ s-ξ) / (γ s-t)) * h₂
  rw [h₄,h₃,show (γ s-ξ)/(γ s-t) = 1 + (t-ξ)/(γ s-t) by field_simp; ring] at h₁
  convert! h₁ using 1
  ring

theorem annular_increment_pos (hm : m < k) (hz : z ≠ ξ)
    (hr : 3 * ‖t-ξ‖ ≤ ‖z-ξ‖)
    (hp : ‖(z-ξ)*deriv (fun y => P.eval y) z / P.eval z‖ ≤ 1) :
    0 < (((k:ℂ)+1-m + ((t-ξ)/(z-t) -
      (z-ξ)*deriv (fun y => P.eval y) z / P.eval z)) / k).re := by
  have h₁ : ‖t-ξ‖ * 2 ≤ ‖z-t‖ := by
    have h : ‖z-ξ‖ ≤ ‖z-t‖ + ‖t-ξ‖ := by
      simpa only [dist_eq_norm] using dist_triangle z t ξ
    linarith
  have h₂ : ‖(t-ξ)/(z-t)‖ ≤ 1/2 := by
    have ht : 0 < ‖z-t‖ := by
      have h : ‖z-ξ‖ ≤ ‖z-t‖ + ‖t-ξ‖ := by
        simpa only [dist_eq_norm] using dist_triangle z t ξ
      linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hz)]
    rw [norm_div,div_le_iff₀ ht]
    linarith
  have h₃ := (abs_le.mp ((Complex.abs_re_le_norm _).trans h₂)).1
  have h₄ := (abs_le.mp ((Complex.abs_re_le_norm _).trans hp)).2
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  apply div_pos _ (by exact_mod_cast Nat.zero_lt_of_lt hm : 0 < (k:ℝ))
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,Complex.natCast_re]
  linarith [show (m:ℝ)+1 ≤ k by exact_mod_cast hm]

theorem annular_threshold (hp : P.eval ξ ≠ 0) :
    ∃ r > (0:ℝ), ∀ z, ‖z-ξ‖ ≤ r →
      ‖(z-ξ)*deriv (fun y => P.eval y) z / P.eval z‖ ≤ 1 := by
  have ha : AnalyticAt ℂ (fun z => P.eval z) ξ :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall P.differentiable)
  have hc := ((continuousAt_id.sub_const ξ).mul ha.deriv.continuousAt).div ha.continuousAt hp
  have ht : ∀ᶠ z in 𝓝 ξ, ‖(z-ξ)*deriv (fun y => P.eval y) z / P.eval z‖ ≤ 1 :=
    hc.norm.eventually (ge_mem_nhds (by simp))
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  exact ⟨r,hr,fun z hz => hh (mem_closedBall.mpr (by rwa [dist_eq_norm]))⟩

end HeunSpectralTrees.Geometry
