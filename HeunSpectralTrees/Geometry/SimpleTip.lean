module

public import HeunSpectralTrees.Geometry.DirectionLabels
public import HeunSpectralTrees.Geometry.TrialGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity at a cancelled simple root -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


variable {a : ℂ}

theorem IsShortestRay.simple_velocity (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0)
    (hx : Tendsto (tipPosition k k ξ γ) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun s : ℝ => (γ s-ξ)/(s:ℂ)) (𝓝[>] 0) (𝓝 a) ∧
    Tendsto (deriv γ) (𝓝[>] 0) (𝓝 a) := by
  have h₁ := hγ.cancel_ratio_limit hk hd hQ hM h hp (show 1+k=k+1 by omega) hk
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [div_self (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)] at h₁
  unfold tipPosition tipScale at hx
  simp only [div_self hk',Real.rpow_one] at hx
  refine ⟨hx,?_⟩
  have hv := hx.div h₁ one_ne_zero
  rw [div_one] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hz := sub_ne_zero.mpr (hγ.regular hk hd hM hs).1
  have hn := hγ.velocity_ne_zero hk hd hQ hM hs
  have hs' := Complex.ofReal_ne_zero.mpr (show 0 < s from hs).ne'
  dsimp only [Pi.div_apply,departureRatio]
  field_simp

theorem IsShortestRay.simple_velocity_slope (hγ : IsShortestRay k Q ξ γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^1 * P) (hp : P.eval ξ ≠ 0)
    (ha : a ≠ 0) (he : a^k = P.eval ξ)
    (hx : Tendsto (tipPosition k k ξ γ) (𝓝[>] 0) (𝓝 a)) :
    ∃ c : ℂ, Tendsto (fun s : ℝ => (deriv γ s - a)/(s:ℂ)) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨h₁,h₂⟩ := hγ.simple_velocity hk hd hQ hM h hp hx
  let f := fun x : ℂ => x^k
  let g := fun x : ℂ => P.eval x
  have hf : HasDerivAt f ((k:ℂ)*a^(k-1)) a := by
    simpa only [mul_one] using! ((hasDerivAt_id' a).fun_pow k)
  have hf' := (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp h₂
  have hg' := (continuousAt_dslope_same.mpr
    (show DifferentiableAt ℂ g ξ from P.differentiable _)).tendsto.comp hγ.tendsto_start
  have hn : dslope f a a ≠ 0 := by
    rw [dslope_same,hf.deriv]
    exact mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ ha)
  refine ⟨_,((h₁.mul hg').div hf' hn).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,hf'.eventually_ne hn] with s hs hn'
  have he' := hγ.arclength hk hd hQ hM hs
  rw [factor_eval h,pow_one] at he'
  have hh := mul_left_cancel₀ (sub_ne_zero.mpr (hγ.regular hk hd hM hs).1) he'
  have h₃ : (γ s-ξ)*dslope g ξ (γ s) = (deriv γ s-a)*dslope f a (deriv γ s) := by
    rw [← smul_eq_mul,← smul_eq_mul,sub_smul_dslope,sub_smul_dslope]
    unfold g f
    rw [he,hh]
  dsimp only [Function.comp_def,Pi.div_apply,Pi.mul_apply]
  rw [div_mul_eq_mul_div,h₃,mul_div_right_comm,mul_div_cancel_right₀ _ (show dslope f a (deriv γ s) ≠ 0 from hn')]

end HeunSpectralTrees.Geometry
