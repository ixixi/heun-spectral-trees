module

public import HeunSpectralTrees.Geometry.TrialJoin
public import HeunSpectralTrees.Geometry.Antipodal
public import HeunSpectralTrees.Geometry.InnerLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform inner distance comparison at the joining time -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem trial_position {a : ℂ} {R : ℝ} (hk : 0 < k) (hm : m < k)
    (hn : m+n=k+1) (ha : a ≠ 0)
    (hx : Tendsto (tipPosition k n ξ γ) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto u l (𝓝[≠] 0))
    {v : ℂ} (hv : Tendsto (fun i => unitDirection (u i)) l (𝓝 v)) (hv' : v ≠ 0)
    (hR : 0 < R) :
    Tendsto (fun i => (γ (trialTime (collisionExponent k m) a R (u i))-ξ)/u i)
      l (𝓝 ((R:ℂ) * (unitDirection a/v))) := by
  have hα := collisionExponent_pos hk hm
  have ht := hx.comp ((trialTime_limit hα ha hR).comp hb)
  refine (((ht.div_const (‖a‖:ℂ)).div hv hv').const_mul (R:ℂ)).congr' ?_
  filter_upwards [hb.eventually self_mem_nhdsWithin] with i hi
  have hu : u i ≠ 0 := hi
  have hu' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  have ha' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hr := Complex.ofReal_ne_zero.mpr hR.ne'
  dsimp only [Pi.div_apply,Function.comp_def,tipPosition,tipScale,unitDirection]
  rw [show (k:ℝ)/n = (collisionExponent k m)⁻¹ by rw [collisionExponent_eq hk hn,inv_div],
    trialTime_normalization hα ha hR hu,Complex.ofReal_div,Complex.ofReal_mul]
  field_simp

theorem trial_distance {a : ℂ} {R : ℝ} (hk : 0 < k) (hm : m < k)
    (hQ : Q ≠ 0) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hn : m+n=k+1) (ha : a ≠ 0)
    (hx : Tendsto (tipPosition k n ξ γ) (𝓝[>] 0) (𝓝 a)) (hR : 0 < R) :
    Tendsto (fun b => distanceTo k Q (ξ+b) (ξ+b)
      {γ (trialTime (collisionExponent k m) a R b)} / collisionScale k m P ξ b -
        innerDistance k m 1 ((R:ℂ)*(unitDirection a/unitDirection b)))
      (𝓝[≠] 0) (𝓝 0) := by
  rw [Filter.tendsto_iff_ultrafilter]
  intro L hL
  have hb : Tendsto id L (𝓝[≠] (0:ℂ)) := tendsto_id.mono_left hL
  obtain ⟨v,hv,ht⟩ := collision_unit_limit L hb
  have hv' := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have h₁ := trial_position hk hm hn ha hx hb ht hv' hR
  have h₂ := inner_distance_limit hk hm hQ hM h hp hb (tendsto_const_nhds (x := (1:ℂ))) h₁
  have h₃ := ((inner_continuous hk hm).tendsto _).comp
    ((tendsto_const_nhds (x := (1:ℂ))).prodMk_nhds
      (((tendsto_const_nhds (x := unitDirection a)).div ht hv').const_mul (R:ℂ)))
  have h₄ := h₂.sub h₃
  rw [sub_self] at h₄
  apply h₄.congr'
  filter_upwards [hb.eventually self_mem_nhdsWithin] with b hb'
  dsimp only [Pi.div_apply,Function.comp_def,id,rescaledDistance]
  rw [mul_one,mul_div_cancel₀ _ (show b ≠ 0 from hb'),add_sub_cancel]

end HeunSpectralTrees.Geometry
