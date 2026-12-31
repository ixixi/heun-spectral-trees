module

public import HeunSpectralTrees.Geometry.SimpleCost
public import HeunSpectralTrees.Geometry.TrialJoin
public import HeunSpectralTrees.Geometry.Phase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform logarithmic lower bound for every cancelled direction -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


open Real

theorem reciprocal_alignment {a b : ℂ} {θ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : unitDirection a = unitDirection b * phase θ) :
    (b/a).re = ‖b‖/‖a‖ * cos θ := by
  have ha' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hb' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  have hn : phase θ ≠ 0 := Complex.exp_ne_zero _
  unfold unitDirection at he
  have ht : b/a = ↑(‖b‖/‖a‖:ℝ) * phase (-θ) := by
    rw [Complex.ofReal_div,phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg]
    change b/a = _ * (phase θ)⁻¹
    field_simp at he ⊢
    linear_combination -he
  rw [ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    phase,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem IsShortestRay.root_trial_log (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hm : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0) :
    ∃ B > (0:ℝ), ∀ᶠ b : ℂ in 𝓝[≠] 0, ∀ θ : ℝ,
      initialDirection ξ γ = unitDirection b * phase θ →
      metricHeight k Q ξ +
        collisionScale k 1 P ξ b * cos θ / k * Real.log (1/‖b‖) - B*‖b‖
        ≤ metricHeight k Q (ξ+b) := by
  have hn : 1+k=k+1 := by omega
  obtain ⟨a,ha,heq,hx⟩ := hγ.tip_coefficient hk hd hQ hM h hp hn hk
  have hd₀ : initialDirection ξ γ = unitDirection a :=
    tendsto_nhds_unique (hγ.initial_direction hk hd hQ hM)
      (hγ.tip_direction_limits hk hd hQ hM h hp hn hk ha hx).1
  have hnorm := cancelled_norm hk hn heq
  have hα : collisionExponent k 1 = 1 := by simp [collisionExponent]
  rw [hα,Real.rpow_one,one_mul] at hnorm
  rw [div_self (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0),one_pow,one_mul] at heq
  obtain ⟨B,hB,hcost⟩ := hγ.simple_cost hk hm hd hQ hM h hp ha heq hx
  refine ⟨B,hB,?_⟩
  filter_upwards [hcost,self_mem_nhdsWithin] with b hb hn' θ hθ
  rw [hd₀] at hθ
  have ht := hγ.height_trial hk hd hQ hM _ hb
  rw [reciprocal_alignment ha hn' hθ] at ht
  rw [collisionScale,hα,Real.rpow_one,← hnorm]
  linarith

end HeunSpectralTrees.Geometry
