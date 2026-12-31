module

public import HeunSpectralTrees.Geometry.InnerReflection
public import HeunSpectralTrees.Geometry.Cancellation
public import HeunSpectralTrees.Geometry.PlaneRatio
public import HeunSpectralTrees.Geometry.DerivativeScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direction control at infinity in the inner metric -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k m : ℕ} {γ : ℝ → ℂ} {s : ℝ}

theorem inner_nonzero (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (hs : 0 < s) : γ s ≠ 0 := by
  intro he
  apply (hγ.regular hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm) hs).2
  rw [he,eval_pow,eval_X,zero_pow hm'.ne']

theorem inner_ratio_deriv (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) (hs : 0 < s) :
    HasDerivAt (departureRatio 1 γ)
      ((collisionExponent k m:ℂ) + (m:ℂ)/k * (γ s)⁻¹) s := by
  have hQ : (X:Polynomial ℂ)^m ≠ 0 := pow_ne_zero _ X_ne_zero
  have hg := hγ.ratio_deriv hk hQ (inner_multiplicity hm) hs
  have hn := inner_nonzero hk hm hm' hγ hs
  have hf : (X:Polynomial ℂ)^m = (X-C (0:ℂ))^m * 1 := by simp
  have he := factor_log_deriv hf hn (hγ.regular hk hQ (inner_multiplicity hm) hs).2
  have h₁ : γ s * deriv (fun z => ((X:Polynomial ℂ)^m).eval z) (γ s) /
      ((X:Polynomial ℂ)^m).eval (γ s) = (m:ℂ) := by
    simpa only [sub_zero,eval_one,deriv_const',mul_zero,zero_div,add_zero] using he
  have h₂ : (γ s-1) * deriv (fun z => ((X:Polynomial ℂ)^m).eval z) (γ s) /
      ((X:Polynomial ℂ)^m).eval (γ s) = (1-(γ s)⁻¹) * (m:ℂ) := by
    rw [← h₁,← mul_div_assoc,← mul_assoc,sub_mul 1 (γ s)⁻¹ (γ s),inv_mul_cancel₀ hn,one_mul]
  rw [h₂] at hg
  convert! hg using 1
  unfold collisionExponent
  push_cast
  ring

theorem inner_ratio_limit (hk : 0 < k) (hm : m < k) (hm' : 0 < m)
    (hγ : IsGeodesicRay k (X^m) 1 γ) :
    Tendsto (fun s : ℝ => departureRatio 1 γ s / (s:ℂ)) atTop
      (𝓝 (collisionExponent k m:ℂ)) := by
  have ht : Tendsto (fun s => (γ s)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    exact (hγ.escape hk (pow_ne_zero _ X_ne_zero) (inner_multiplicity hm)).inv_tendsto_atTop
  have h := (ht.const_mul ((m:ℂ)/k)).const_add (collisionExponent k m:ℂ)
  rw [mul_zero,add_zero] at h
  apply slope_atTop_of_deriv _ h
  exact (eventually_gt_atTop 0).mono (fun _ hs => inner_ratio_deriv hk hm hm' hγ hs)

end HeunSpectralTrees.Geometry
