module

public import HeunSpectralTrees.Geometry.AnnularCoordinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing of the logarithmic primitive at the cancelled tip -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ z b : ℂ} {γ : ℝ → ℂ}
    {θ α ρ r s : ℝ} {V R : AnnularPair → ℂ} {ι : Type*} {l : Filter ι} {u : ι → ℂ}


theorem rayLog_weighted_limit (ha : 0 < α) (hu : Tendsto u l (𝓝[≠] 0))
    (hd : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    Tendsto (fun i => Complex.exp ((α:ℂ)*rayLog θ (u i))) l (𝓝 0) ∧
    Tendsto (fun i => Complex.exp ((α:ℂ)*rayLog θ (u i)) * rayLog θ (u i)) l (𝓝 0) := by
  have hn : ∀ᶠ i in l, u i ≠ 0 := hu.eventually self_mem_nhdsWithin
  have h₁ := (tendsto_nhds_of_tendsto_nhdsWithin hu).norm
  rw [norm_zero] at h₁
  have h₂ : Tendsto (fun i => ‖u i‖) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₁,hn.mono fun _ h => norm_pos_iff.mpr h⟩
  have h₃ := h₁.rpow_const (p := α) (Or.inr ha.le)
  rw [Real.zero_rpow ha.ne'] at h₃
  have h₄ := (tendsto_log_mul_rpow_nhdsGT_zero ha).comp h₂
  have ht := (rayArg_limit hd).const_mul α
  have hv := (Complex.continuous_ofReal.tendsto _).comp h₃
  have hw := (Complex.continuous_ofReal.tendsto _).comp h₄
  have hA := (continuous_phase.tendsto _).comp ht
  have hB := ((Complex.continuous_ofReal.tendsto _).comp (rayArg_limit hd)).mul_const Complex.I
  rw [Complex.ofReal_zero] at hv hw
  constructor
  · have hm := hv.mul hA
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [rayLog_limit hn hd,hn] with i h hi
    rw [h.1,polar_exponential (norm_pos_iff.mpr hi)]
    rfl
  · have hm := (hw.mul hA).add ((hv.mul hA).mul hB)
    simp only [zero_mul,zero_add] at hm
    refine hm.congr' ?_
    filter_upwards [rayLog_limit hn hd,hn] with i h hi
    simp only [Function.comp_apply,h.1,polar_exponential (norm_pos_iff.mpr hi),Complex.ofReal_mul]
    ring

theorem outerCoordinate_zero (hk : 0 < k) (hm : m < k)
    (hV : AnalyticAt ℂ V 0) (hR : AnalyticAt ℂ R 0)
    (hu : Tendsto u l (𝓝[≠] 0))
    (hd : Tendsto (fun i => unitDirection (u i)) l (𝓝 (phase θ))) :
    Tendsto (fun i => outerCoordinate k m P ξ θ V R (0,u i)) l (𝓝 0) := by
  obtain ⟨ha,hb⟩ := rayLog_weighted_limit (collisionExponent_pos hk hm) hu hd
  have ht : Tendsto (fun i => (u i,(0:ℂ))) l (𝓝 0) :=
    (tendsto_nhds_of_tendsto_nhdsWithin hu).prodMk_nhds tendsto_const_nhds
  have hf := ((ha.mul (hV.continuousAt.tendsto.comp ht)).add
    (hb.mul (hR.continuousAt.tendsto.comp ht))).const_mul (branchScale k m P ξ θ)
  rw [zero_mul,zero_mul,zero_add,mul_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with i hi
  have hn : u i ≠ 0 := hi
  simp only [outerCoordinate,annularValue,annularPoint_rayLog _ _ hn,zero_div,Function.comp_apply]
  ring

end HeunSpectralTrees.Geometry
