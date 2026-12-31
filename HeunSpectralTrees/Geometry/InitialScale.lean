module

public import HeunSpectralTrees.Geometry.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The first-order ratio and the leading power at the moving mark -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Set Filter
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t : ℂ} {γ : ℝ → ℂ}

def coneExponent (k : ℕ) : ℝ := 1 + 1 / (k:ℝ)

theorem coneExponent_pos (k : ℕ) : 0 < coneExponent k := by
  unfold coneExponent
  positivity

theorem IsShortestRay.tendsto_start (hγ : IsShortestRay k Q t γ) :
    Tendsto γ (𝓝[>] 0) (𝓝 t) := by
  have h := hγ.2.1.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,hγ.1 0 le_rfl] at h
  exact h

theorem IsShortestRay.ratio_continuous (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ContinuousWithinAt (departureRatio t γ) (Ioi 0) 0 := by
  have ht := hγ.tendsto_start
  have h₁ := ((ht.sub_const t).pow (k+1)).div (Q.continuous.continuousAt.tendsto.comp ht) hq
  have h₂ : Tendsto (fun s => departureRatio t γ s ^ k) (𝓝[>] 0) (𝓝 0) := by
    rw [sub_self,zero_pow (Nat.succ_ne_zero _),zero_div] at h₁
    exact h₁.congr' (Eventually.mono self_mem_nhdsWithin fun _ hs =>
      (hγ.ratio_pow hk hd hQ hm hs).symm)
  have hk' : 0 < 1/(k:ℝ) := by positivity
  have h₃ := h₂.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr hk'.le)
  rw [norm_zero,Real.zero_rpow hk'.ne'] at h₃
  rw [ContinuousWithinAt,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine h₃.congr' (Eventually.of_forall fun u => ?_)
  rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
    mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]

theorem IsShortestRay.ratio_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    Tendsto (fun s : ℝ => departureRatio t γ s / (s:ℂ)) (𝓝[>] 0)
      (𝓝 (coneExponent k : ℂ)) := by
  have ht := hγ.tendsto_start
  have hA : AnalyticAt ℂ (fun z => Q.eval z) t :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall Q.differentiable)
  have hh := ((ht.sub_const t).mul (hA.deriv.continuousAt.tendsto.comp ht)).div
    (hA.continuousAt.tendsto.comp ht) hq
  have hlim := ((hh.const_sub 1).div_const (k:ℂ)).const_add 1
  have hlim' : Tendsto (fun s => deriv (departureRatio t γ) s) (𝓝[>] 0)
      (𝓝 (coneExponent k : ℂ)) := by
    rw [sub_self,zero_mul,zero_div,sub_zero] at hlim
    simp only [coneExponent,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_div,Complex.ofReal_natCast]
    exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun _ hs =>
      (hγ.ratio_deriv hk hd hQ hm hs).deriv.symm)
  have hder := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ hs => (hγ.ratio_deriv hk hd hQ hm hs).differentiableAt.differentiableWithinAt)
    (hγ.ratio_continuous hk hd hQ hm hq) self_mem_nhdsWithin hlim'
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hder.Ioi_of_Ici
  refine hslope.congr' (Eventually.of_forall fun s => ?_)
  rw [slope,sub_zero,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl],
    vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,mul_comm]
  exact (div_eq_mul_inv _ _).symm

/-- This positive real scale absorbs the fractional Euclidean speed
of a ray at its moving marked point. -/
def departureScale (k : ℕ) (s : ℝ) : ℝ := s ^ ((k:ℝ)/(k+1:ℝ))

theorem departureScale_pos (k : ℕ) {s : ℝ} (hs : 0 < s) : 0 < departureScale k s :=
  Real.rpow_pos_of_pos hs _

theorem departureScale_pow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    (departureScale k s : ℂ) ^ (k+1) = (s:ℂ) ^ k := by
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,departureScale,← Real.rpow_mul_natCast hs.le,
    Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]

theorem IsShortestRay.scaled_power_limit (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    Tendsto (fun s : ℝ => ((γ s-t)/(departureScale k s:ℂ)) ^ (k+1)) (𝓝[>] 0)
      (𝓝 ((coneExponent k:ℂ)^k * Q.eval t)) := by
  have h := ((hγ.ratio_limit hk hd hQ hm hq).pow k).mul
    (Q.continuous.continuousAt.tendsto.comp hγ.tendsto_start)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  have hq' := (hγ.regular hk hd hm hu').2
  rw [div_pow,div_pow,departureScale_pow k hu',hγ.ratio_pow hk hd hQ hm hu',
    div_right_comm]
  exact div_mul_cancel₀ _ hq'

end HeunSpectralTrees.Geometry
