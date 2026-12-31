module

public import HeunSpectralTrees.Periods.Relative
public import HeunSpectralTrees.Geometry.Ratio
import Mathlib.Tactic.Ring

/-! # Terminal normalization of the lift selected by a shortest ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Bornology Metric Set
open scoped Topology

variable {k : ℕ} {t s w : ℂ} {Q : ℂ[X]} {γ : ℝ → ℂ}

theorem end_at_infinity (hk : 0 < k) (hQ : Q.Monic) (hw : w ≠ 0) (s : ℂ) :
    Tendsto (endZ w) (𝓝[>] 0) (cobounded ℂ) ∧
    Tendsto (fun x => endZ w x * endY k Q w s x) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)*w) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto (0:ℝ)).mul_const w).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have ho : ∀ᶠ (x : ℝ) in 𝓝[>] (0:ℝ), (x:ℂ)*w ≠ 0 :=
    Eventually.mono self_mem_nhdsWithin fun x hx =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)) hw
  have hc := (endFactor_analytic hk (rootRegion_near_zero k hQ).self_of_nhds
    (by simp [Complex.one_mem_slitPlane] : 1-s*(0:ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto
  rw [endFactor_zero k hQ] at hc
  constructor
  · apply tendsto_inv₀_nhdsNE_zero.comp (f := fun x : ℝ => (x:ℂ)*w)
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ht,ho⟩
  · apply (hc.comp ht).congr'
    filter_upwards [ho] with x hx
    rw [endZ,endY,inv_mul_cancel_left₀ hx]
    rfl

theorem end_agree (hk : 0 < k) (hQ : Q.Monic) (t : ℂ) :
    ∀ᶠ w in 𝓝 0, endFactor k Q t w = Geometry.endFactor k Q t w := by
  have hd : HasStrictDerivAt (fun x : ℂ => x ^ k) (k:ℂ) 1 := by
    simpa only [one_pow,mul_one] using hasStrictDerivAt_pow k (1:ℂ)
  have hi := hd.eventually_left_inverse (Nat.cast_ne_zero.mpr hk.ne')
  have ht := (endFactor_analytic hk (rootRegion_near_zero k hQ).self_of_nhds
    (by simp [Complex.one_mem_slitPlane] : 1-t*(0:ℂ) ∈ Complex.slitPlane)).continuousAt.tendsto
  have hu := (Geometry.endFactor_differentiable k hQ t).continuousAt.tendsto
  rw [endFactor_zero k hQ] at ht
  rw [Geometry.endFactor_zero k hQ] at hu
  filter_upwards [ht.eventually hi,hu.eventually hi] with u hu' hu''
  rw [← hu',← hu'',endFactor,Geometry.endFactor,div_pow,rootFactor_pow hk,
    one_div,Complex.cpow_nat_inv_pow _ hk.ne',Complex.cpow_nat_inv_pow _ hk.ne']

theorem ray_end (hγ : Geometry.IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    ∀ᶠ T in atTop, (deriv γ T)⁻¹ = endY k Q (γ T)⁻¹ t 1 := by
  have he := tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm)
  filter_upwards [hγ.end_velocity hk hd hQ hm,
    (tendsto_inv₀_cobounded.comp he).eventually (end_agree hk hQ t)] with T hv hf
  change endFactor k Q t (γ T)⁻¹ = Geometry.endFactor k Q t (γ T)⁻¹ at hf
  rw [endY,Complex.ofReal_one,one_mul,hf,hv.1.deriv,inv_inv,Geometry.endDifferential,
    div_eq_mul_inv,mul_comm]

end HeunSpectralTrees.Periods
