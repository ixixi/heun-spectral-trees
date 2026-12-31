module

public import HeunSpectralTrees.Geometry.TrialPower
public import HeunSpectralTrees.Geometry.TrialLimit
public import HeunSpectralTrees.Geometry.FarTrial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform height lower bound for every cancelled direction -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Real

theorem IsShortestRay.root_trial_power (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hα : collisionExponent k m < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℂ in 𝓝[≠] 0, ∀ θ ∈ Icc (-π) π,
      initialDirection ξ γ = unitDirection b * phase θ →
      metricHeight k Q ξ +
        collisionScale k m P ξ b * (innerConstant k m * cos (collisionExponent k m * θ) - ε)
        ≤ metricHeight k Q (ξ+b) := by
  let α := collisionExponent k m
  have hpos : 0 < α := collisionExponent_pos hk hm
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show m ≤ k+1 by omega)
  obtain ⟨a,ha,heq,hx⟩ := hγ.tip_coefficient hk hd hQ hM h hp hn.symm (by omega)
  have hd₀ : initialDirection ξ γ = unitDirection a :=
    tendsto_nhds_unique (hγ.initial_direction hk hd hQ hM)
      (hγ.tip_direction_limits hk hd hQ hM h hp hn.symm (by omega) ha hx).1
  obtain ⟨A,_,hA⟩ := hγ.power_trial hk hm hd hQ hM h hp hα
  have htail : Tendsto (fun R : ℝ => (A*‖a‖/α)*R^(α-1)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using! (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).const_mul (A*‖a‖/α)
  have hε : 0 < ε/3 := by positivity
  obtain ⟨R,hR,hb₁,hb₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((inner_polar_limit hk hm hα hε).and (htail.eventually (gt_mem_nhds hε)))).exists
  have hl := trial_distance hk hm hQ.ne_zero hM h hp hn.symm ha hx hR
  filter_upwards [hl.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with b hd' hb θ hθ hθ'
  have hn' : b ≠ 0 := hb
  have hn'' : unitDirection b ≠ 0 := by rw [← phase_arg hn']; exact phase_ne _
  rw [hd₀] at hθ'
  rw [hθ',mul_div_cancel_left₀ _ hn''] at hd'
  let σ := collisionScale k m P ξ b
  let s := trialTime α a R b
  let D := distanceTo k Q (ξ+b) (ξ+b) {γ s}
  have hσ : 0 < σ := collisionScale_pos _ _ hp hn'
  have hs : 0 < s := trialTime_pos α ha hR hn'
  have hs' : s = σ * (R^α/α) := trialTime_scale hk hn.symm heq hR b
  have ht : A*‖b‖*s^(1-α⁻¹) ≤ σ*(ε/3) := by
    rw [mul_assoc,trialTime_tail hpos ha hR hn',show trialTime α a R b = _ from hs']
    apply le_trans _ (mul_le_mul_of_nonneg_left hb₂.le hσ.le)
    rw [Real.rpow_sub_one hR.ne']
    exact le_of_eq (by ring)
  have hu : D ≤ σ*(R^α/α - innerConstant k m*cos (α*θ) + 2*(ε/3)) := by
    change D/σ - innerDistance k m 1 ((R:ℂ)*phase θ) < ε/3 at hd'
    have hr := (abs_lt.mp (hb₁ θ hθ)).2
    rw [mul_comm,← div_le_iff₀ hσ]
    unfold α
    linarith
  have hv : metricHeight k Q ξ + s ≤ metricHeight k Q (ξ+b) + D + A*‖b‖*s^(1-α⁻¹) :=
    hA b s hs
  change metricHeight k Q ξ + σ*(innerConstant k m*cos (α*θ)-ε) ≤ metricHeight k Q (ξ+b)
  linarith

end HeunSpectralTrees.Geometry
