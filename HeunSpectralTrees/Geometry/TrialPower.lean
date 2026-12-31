module

public import HeunSpectralTrees.Geometry.TrialSegment
public import HeunSpectralTrees.Geometry.TrialGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Outer comparison along an arbitrary cancelled ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {Q P : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}
theorem IsShortestRay.power_trial (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hm : m < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (h : Q = (X-C t)^m*P) (hp : P.eval t ≠ 0) (ha : collisionExponent k m < 1) :
    ∃ A > (0:ℝ), ∀ b : ℂ, ∀ s > 0,
      metricHeight k Q t + s ≤ metricHeight k Q (t+b) +
        distanceTo k Q (t+b) (t+b) {γ s} + A*‖b‖*s^(1-(collisionExponent k m)⁻¹) := by
  let p := (collisionExponent k m)⁻¹
  have hp' : 1 < p := one_lt_inv₀ (collisionExponent_pos hk hm) |>.mpr ha
  obtain ⟨C,hC,hg⟩ := hγ.trial_growth hk hm hd hQ hM h hp
  refine ⟨C/(p-1),div_pos hC (sub_pos.mpr hp'),?_⟩
  intro b s hs
  let e := distanceTo k Q (t+b) (t+b) {γ s} + C/(p-1)*‖b‖*s^(1-p) - s
  have he : ∀ᶠ r in atTop, distanceTo k Q (t+b) (t+b) {γ r} ≤ e+r := by
    filter_upwards [eventually_ge_atTop s] with r hr
    have h₁ := hγ.trial_segment hk hd hQ hM hp' hC hs hr (fun x hx => hg x (hs.trans_le hx)) b
    refine (distanceTo_triangle hk hd hM (t+b) (t+b) (γ s) (γ r)).trans ?_
    exact (add_le_add_right h₁ _).trans_eq (by unfold e; ring)
  have hh := hγ.height_trial hk hd hQ hM _ he
  unfold e p at hh
  linarith

end HeunSpectralTrees.Geometry
