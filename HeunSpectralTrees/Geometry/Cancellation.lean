module

public import HeunSpectralTrees.Geometry.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ratio after cancelling a root at the marked point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k m n : ℕ} {Q P : Polynomial ℂ} {t z : ℂ} {γ : ℝ → ℂ}

theorem factor_eval (h : Q = (X-C t)^m * P) (z : ℂ) :
    Q.eval z = (z-t)^m * P.eval z := by
  rw [h,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

theorem factor_log_deriv (h : Q = (X-C t)^m * P) (hz : z ≠ t) (hq : Q.eval z ≠ 0) :
    (z-t)*deriv (fun y => Q.eval y) z / Q.eval z =
      (m:ℂ) + (z-t)*deriv (fun y => P.eval y) z / P.eval z := by
  have he : (fun y => Q.eval y) = (fun y => (y-t)^m * P.eval y) := funext (factor_eval h)
  have hp : P.eval z ≠ 0 := right_ne_zero_of_mul ((factor_eval h z).symm.trans_ne hq)
  have ht := sub_ne_zero.mpr hz
  have hd := ((((hasDerivAt_id' z).sub_const t).fun_pow m).fun_mul
    (P.differentiable z).hasDerivAt).deriv
  rw [he,hd,factor_eval h]
  have hh : (m:ℂ) * (z-t)^(m-1) * (z-t) = (m:ℂ) * (z-t)^m := by
    by_cases hm : m = 0
    · simp [hm]
    rw [mul_assoc,pow_sub_one_mul hm]
  field_simp
  linear_combination P.eval z * hh

theorem IsShortestRay.cancel_ratio_pow (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hn : m+n=k+1) {s : ℝ} (hs : 0 < s) :
    departureRatio t γ s ^ k = (γ s-t)^n / P.eval (γ s) := by
  rw [hγ.ratio_pow hk hd hQ hm hs,factor_eval h,← hn,pow_add,
    mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr (hγ.regular hk hd hm hs).1))]

theorem IsShortestRay.cancel_ratio_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (h : Q = (X-C t)^m * P)
    (hp : P.eval t ≠ 0) (hn : m+n=k+1) (hn₀ : 0 < n) :
    Tendsto (fun s : ℝ => departureRatio t γ s / (s:ℂ)) (𝓝[>] 0)
      (𝓝 ((n:ℂ)/k)) := by
  have ht := hγ.tendsto_start
  have hA : AnalyticAt ℂ (fun z => P.eval z) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall P.differentiable)
  have hB := hA.continuousAt.tendsto.comp ht
  have hcont : ContinuousWithinAt (departureRatio t γ) (Ioi 0) 0 := by
    have h₁ := ((ht.sub_const t).pow n).div hB hp
    have h₂ : Tendsto (fun s => departureRatio t γ s ^ k) (𝓝[>] 0) (𝓝 0) := by
      rw [sub_self,zero_pow hn₀.ne',zero_div] at h₁
      exact h₁.congr' (Eventually.mono self_mem_nhdsWithin fun _ hs =>
        (hγ.cancel_ratio_pow hk hd hQ hm h hn hs).symm)
    have hk' : 0 < 1/(k:ℝ) := by positivity
    have h₃ := h₂.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr hk'.le)
    rw [norm_zero,Real.zero_rpow hk'.ne'] at h₃
    rw [ContinuousWithinAt,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine h₃.congr' (Eventually.of_forall fun u => ?_)
    rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
      mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]
  have hh := ((ht.sub_const t).mul (hA.deriv.continuousAt.tendsto.comp ht)).div hB hp
  have hlim := (((hh.const_add (m:ℂ)).const_sub 1).div_const (k:ℂ)).const_add 1
  have hlim' : Tendsto (fun s => deriv (departureRatio t γ) s) (𝓝[>] 0)
      (𝓝 ((n:ℂ)/k)) := by
    have he : (1:ℂ) + (1-m)/k = (n:ℂ)/k := by
      have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have hn' : (m:ℂ)+n = (k:ℂ)+1 := by exact_mod_cast hn
      field_simp
      linear_combination -hn'
    rw [sub_self,zero_mul,zero_div,add_zero,he] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hs₁,hs₂⟩ := hγ.regular hk hd hm hs
    rw [(hγ.ratio_deriv hk hd hQ hm hs).deriv,factor_log_deriv h hs₁ hs₂]
    rfl
  have hder := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ hs => (hγ.ratio_deriv hk hd hQ hm hs).differentiableAt.differentiableWithinAt)
    hcont self_mem_nhdsWithin hlim'
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hder.Ioi_of_Ici
  refine hslope.congr' (Eventually.of_forall fun s => ?_)
  rw [slope,sub_zero,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl],
    vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,mul_comm]
  exact (div_eq_mul_inv _ _).symm

end HeunSpectralTrees.Geometry
