module

public import HeunSpectralTrees.Geometry.PlaneVelocity
public import HeunSpectralTrees.Geometry.InitialScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Velocity ratio at the finite end for a free phase -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ}
variable {t : ℂ} {γ : ℝ → ℂ}

theorem IsGeodesicRay.tendsto_start (hγ : IsGeodesicRay k Q t γ) :
    Tendsto γ (𝓝[>] 0) (𝓝 t) := by
  have h := hγ.2.1.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt,hγ.1 0 le_rfl] at h
  exact h

theorem IsGeodesicRay.ratio_continuous (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0) :
    ContinuousWithinAt (departureRatio t γ) (Ioi 0) 0 := by
  have ht := hγ.tendsto_start
  obtain ⟨c,hc,h⟩ := hγ.constant_phase hk hQ hm
  have h₁ := ((ht.sub_const t).pow (k+1)).div
    ((Q.continuous.continuousAt.tendsto.comp ht).mul_const c)
    (mul_ne_zero hq (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)))
  have h₂ : Tendsto (fun s => departureRatio t γ s ^ k) (𝓝[>] 0) (𝓝 0) := by
    rw [sub_self,zero_pow (Nat.succ_ne_zero _),zero_div] at h₁
    refine h₁.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (γ s - t) ^ (k+1) / (Q.eval (γ s) * c) = departureRatio t γ s ^ k
    rw [departureRatio,div_pow,pow_succ',← h s hs,
      mul_div_mul_left _ _ (sub_ne_zero.mpr (hγ.regular hk hQ hm hs).1)]
  have hk' : 0 < 1/(k:ℝ) := by positivity
  have h₃ := h₂.norm.rpow_const (show ‖(0:ℂ)‖ ≠ 0 ∨ 0 ≤ 1/(k:ℝ) from Or.inr hk'.le)
  rw [norm_zero,Real.zero_rpow hk'.ne'] at h₃
  rw [ContinuousWithinAt,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine h₃.congr' (Eventually.of_forall fun u => ?_)
  rw [norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),
    mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℝ) ≠ 0),Real.rpow_one]

theorem IsGeodesicRay.ratio_limit (hγ : IsGeodesicRay k Q t γ)
    (hk : 0 < k) (hQ : Q ≠ 0)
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
      (hγ.ratio_deriv hk hQ hm hs).deriv.symm)
  have hder := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun _ hs => (hγ.ratio_deriv hk hQ hm hs).differentiableAt.differentiableWithinAt)
    (hγ.ratio_continuous hk hQ hm hq) self_mem_nhdsWithin hlim'
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hder.Ioi_of_Ici
  refine hslope.congr' (Eventually.of_forall fun s => ?_)
  rw [slope,sub_zero,show departureRatio t γ 0 = 0 by simp [departureRatio,hγ.1 0 le_rfl],
    vsub_eq_sub,sub_zero,Complex.real_smul,Complex.ofReal_inv,mul_comm]
  exact (div_eq_mul_inv _ _).symm

end HeunSpectralTrees.Geometry
