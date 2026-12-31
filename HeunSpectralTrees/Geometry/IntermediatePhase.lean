module

public import HeunSpectralTrees.Geometry.IntermediateBound
public import HeunSpectralTrees.Geometry.IntermediateEscape
public import HeunSpectralTrees.Geometry.SignedInner
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrete directions in the annular passage -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {ξ : ℂ} {γ δ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {u : ι → ℂ} {G : ι → ℝ → ℂ} {S : ι → ℝ}


theorem center_ratio_power {t : ℂ} (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hM : ∀ z, Q.rootMultiplicity z < k) (h : Q = (X-C ξ)^m * P)
    (hn : m+n=k+1) {s : ℝ} (hs : 0 < s) (hz : γ s ≠ ξ) :
    (γ s-ξ)^n = P.eval (γ s) * departureRatio ξ γ s ^ k * (1+(t-ξ)/(γ s-t)) := by
  have ht := sub_ne_zero.mpr (hγ.regular hk hd hM hs).1
  have hv := hγ.velocity_ne_zero hk hd hQ hM hs
  have hh := hγ.arclength hk hd hQ hM hs
  rw [factor_eval h] at hh
  apply mul_right_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hz))
  rw [show 1+(t-ξ)/(γ s-t) = (γ s-ξ)/(γ s-t) by field_simp; ring,
      show P.eval (γ s) * departureRatio ξ γ s ^ k * ((γ s-ξ)/(γ s-t)) * (γ s-ξ)^m =
        (γ s-ξ)^m * P.eval (γ s) * departureRatio ξ γ s ^ k * ((γ s-ξ)/(γ s-t)) by ring,
      ← hh,← pow_add, Nat.add_comm n m, hn, pow_succ,departureRatio,div_pow]
  field_simp

theorem intermediate_ratio [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ)) :
    Tendsto (fun p => departureRatio ξ (G p.1) p.2 / (p.2:ℂ))
      (intermediate l (fun i => collisionScale k m P ξ (u i))) (𝓝 (collisionExponent k m:ℂ)) := by
  let σ := fun i => collisionScale k m P ξ (u i)
  let L := intermediate l σ
  have hσ : ∀ᶠ i in l, 0 < σ i :=
    (hb.eventually self_mem_nhdsWithin).mono fun i hi => collisionScale_pos k m hp hi
  have hi : Tendsto Prod.fst L l := intermediate_fst
  have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := intermediate_snd
  have hz := collision_near hk hd hQ hM (hb.comp hi) (hi.eventually hg) hs
  have hu := collision_inverse hk hm hd hM h hp (hb.comp hi) (hi.eventually hg)
    hs intermediate_div
  have ha : AnalyticAt ℂ (fun z => P.eval z) ξ :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall P.differentiable)
  have hv := ((hz.sub_const ξ).mul (ha.deriv.continuousAt.tendsto.comp hz)).div
    (ha.continuousAt.tendsto.comp hz) hp
  have hw := ((hu.sub hv).const_add ((k:ℂ)+1-m)).div_const (k:ℂ)
  have he : ((k:ℂ)+1-m)/k = (collisionExponent k m:ℂ) := by
    unfold collisionExponent
    push_cast
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  rw [sub_self,zero_mul,zero_div,sub_zero,add_zero,he] at hw
  let D := fun i s => ((k:ℂ)+1-m + (u i/(G i s-(ξ+u i)) -
    (G i s-ξ)*deriv (fun z => P.eval z) (G i s) / P.eval (G i s))) / k
  refine intermediate_slope (F := fun i => departureRatio ξ (G i)) (D := D) hσ ?_ hw
    (collision_ratio_bound hk hm hd hQ hM h hp hb hg hm' hγ)
  filter_upwards [hi.eventually hg,hs.eventually self_mem_nhdsWithin] with ⟨i,s⟩ hg' hs'
  have hne : G i s ≠ ξ := by
    intro h₁
    apply (hg'.regular hk hd hM hs').2
    rw [h₁,factor_eval h,sub_self,zero_pow hm'.ne',zero_mul]
  have hder := hg'.center_ratio_deriv hk hd hQ hM h hs' hne
  rw [add_sub_cancel_left] at hder
  exact hder

theorem intermediate_phase [l.NeBot] (hk : 0 < k) (hm : m < k)
    (hd : Q.natDegree = k+1) (hQ : Q.Monic) (hM : ∀ z, Q.rootMultiplicity z < k)
    (h : Q = (X-C ξ)^m * P) (hp : P.eval ξ ≠ 0)
    (hb : Tendsto u l (𝓝[≠] 0))
    (hg : ∀ᶠ i in l, IsShortestRay k Q (ξ+u i) (G i))
    (hm' : 0 < m) (hγ : Tendsto (fun i => innerRay k m P ξ (u i) (G i)) l (𝓝 γ)) (hn : m+n=k+1) :
    Tendsto (fun p => unitDirection (G p.1 p.2-ξ) ^ n)
      (intermediate l (fun i => collisionScale k m P ξ (u i))) (𝓝 (unitDirection (P.eval ξ))) := by
  let L := intermediate l (fun i => collisionScale k m P ξ (u i))
  have hi : Tendsto Prod.fst L l := intermediate_fst
  have hs : Tendsto Prod.snd L (𝓝[>] (0:ℝ)) := intermediate_snd
  have hz := collision_near hk hd hQ hM (hb.comp hi) (hi.eventually hg) hs
  have hu := collision_inverse hk hm hd hM h hp (hb.comp hi) (hi.eventually hg)
    hs intermediate_div
  have hd₀ := intermediate_ratio hk hm hd hQ hM h hp hb hg hm' hγ
  have hc := collisionExponent_pos hk hm
  have h₀ := unitDirection_tendsto hd₀ (Complex.ofReal_ne_zero.mpr hc.ne')
  have h₁ := unitDirection_tendsto (P.continuous.continuousAt.tendsto.comp hz) hp
  have h₂ := unitDirection_tendsto (hu.const_add 1) (by simp)
  have he : unitDirection (collisionExponent k m:ℂ) = 1 := by
    rw [unitDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,
      div_self (Complex.ofReal_ne_zero.mpr hc.ne')]
  rw [he] at h₀
  rw [add_zero,show unitDirection 1 = 1 by simp [unitDirection]] at h₂
  have h₃ := (h₁.mul (h₀.pow k)).mul h₂
  rw [one_pow,mul_one,mul_one] at h₃
  apply h₃.congr'
  filter_upwards [hi.eventually hg,hs.eventually self_mem_nhdsWithin] with ⟨i,s⟩ hg' hs'
  have hne : G i s ≠ ξ := by
    intro h₄
    apply (hg'.regular hk hd hM hs').2
    rw [h₄,factor_eval h,sub_self,zero_pow hm'.ne',zero_mul]
  have hpw := center_ratio_power hg' hk hd hQ hM h hn hs' hne
  rw [add_sub_cancel_left] at hpw
  simp only [Function.comp_apply,unitDirection_div _ (show 0 < s from hs'),
    ← unitDirection_pow,← unitDirection_mul,hpw]

end HeunSpectralTrees.Geometry
