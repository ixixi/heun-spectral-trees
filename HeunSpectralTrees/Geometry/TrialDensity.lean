module

public import HeunSpectralTrees.Geometry.TrialRay
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the relative density with its linear term -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t z : ℂ} {γ : ℝ → ℂ} {s r : ℝ}

theorem relative_density_eq (b : ℂ) (hz : z ≠ t) :
    relativeDensity k t (t+b) z = ‖1-b/(z-t)‖ ^ (1/(k:ℝ)) := by
  rw [relativeDensity,show z-(t+b) = (z-t)-b by ring,sub_div,div_self (sub_ne_zero.mpr hz)]

theorem relative_density_bound (hk : 0 < k) (b : ℂ) (hz : z ≠ t) :
    relativeDensity k t (t+b) z ≤ 1 + ‖b‖/‖z-t‖ := by
  rw [relative_density_eq b hz,← norm_div]
  have hp : 1 / (k:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<k)).mpr
    (by rw [one_mul]; exact_mod_cast hk)
  have he := norm_sub_le (1:ℂ) (b/(z-t))
  rw [norm_one] at he
  exact (Real.rpow_le_rpow (norm_nonneg _) he (by positivity)).trans
    (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) hp)

theorem relative_density_linear (hk : 0 < k) (b : ℂ) (hz : z ≠ t) :
    relativeDensity k t (t+b) z ≤
      1 - (b/(z-t)).re/k + ‖b/(z-t)‖^2/(2*k) := by
  rw [relative_density_eq b hz]
  let w := b/(z-t)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<k)).mpr
    (by simpa using hk')
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ ‖1-w‖-1 by linarith [norm_nonneg (1-w)]) (by positivity) hp
  rw [add_sub_cancel] at h
  apply h.trans
  have he : ‖1-w‖^2 = 1-2*w.re + ‖w‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  change _ ≤ 1 - w.re/k + ‖w‖^2/(2*k)
  have hk'' : 0 < (k:ℝ) := by positivity
  field_simp
  nlinarith [sq_nonneg (‖1-w‖-1)]

theorem IsShortestRay.continuous_relative (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : 0 < s) (u : ℂ) (r : ℝ) :
    ContinuousOn (fun x => relativeDensity k t u (γ x)) (Icc s r) := by
  exact ((hγ.2.1.sub continuous_const).continuousOn.div
    (hγ.2.1.sub continuous_const).continuousOn (fun _ hx =>
      sub_ne_zero.mpr (hγ.regular hk hd hm (hs.trans_le hx.1)).1)).norm.rpow_const
      (fun _ _ => Or.inr (by positivity))

theorem IsShortestRay.trial_tail (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hs : 0 < s) (hr : s ≤ r) (u : ℂ) :
    distanceTo k Q u (γ s) {γ r} ≤ ∫ x in s..r, relativeDensity k t u (γ x) := by
  refine trial_path hr (fun x hx => (hγ.acceleration hk hd hm (hs.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hγ.differentiableAt hk hd hm (hs.trans_le hx.1)) ?_
    (fun x hx => hγ.relative_speed hk hd hQ hm (hs.trans_le hx.1) u)
  exact hγ.continuous_relative hk hd hm hs u r

end HeunSpectralTrees.Geometry
