module

public import HeunSpectralTrees.Geometry.TrialGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the comparison time on the cancelled ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m n : ℕ} {P : Polynomial ℂ} {t b a : ℂ} {R α : ℝ}

def trialTime (α : ℝ) (a : ℂ) (R : ℝ) (b : ℂ) : ℝ :=
  (‖b‖*R/‖a‖)^α

theorem trialTime_pos (α : ℝ) (ha : a ≠ 0) (hR : 0 < R) (hb : b ≠ 0) :
    0 < trialTime α a R b :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (norm_pos_iff.mpr hb) hR) (norm_pos_iff.mpr ha)) _

theorem trialTime_limit (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R) :
    Tendsto (trialTime α a R) (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h := ((((show Tendsto id (𝓝 (0:ℂ)) (𝓝 0) from tendsto_id).norm.mul_const R).div_const ‖a‖).rpow_const
      (Or.inr hα.le))
    rw [norm_zero,zero_mul,zero_div,Real.zero_rpow hα.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with b hb using trialTime_pos α ha hR hb

theorem cancelled_norm (hk : 0 < k) (hn : m+n=k+1)
    (he : a^n = ((n:ℂ)/k)^k*P.eval t) :
    ‖a‖^(collisionExponent k m) = collisionExponent k m * ‖P.eval t‖^(1/(k:ℝ)) := by
  have h := congrArg norm he
  rw [norm_mul,norm_pow,norm_pow,norm_div,Complex.norm_natCast,Complex.norm_natCast] at h
  rw [collisionExponent_eq hk hn,div_eq_mul_inv (n:ℝ),Real.rpow_mul (norm_nonneg _)]
  rw [Real.rpow_natCast,h,Real.mul_rpow (by positivity) (norm_nonneg _),
    Real.pow_rpow_inv_natCast (by positivity) hk.ne',one_div,div_eq_mul_inv]

theorem trialTime_normalization (hα : 0 < α) (ha : a ≠ 0)
    (hR : 0 < R) (hb : b ≠ 0) :
    (trialTime α a R b)^α⁻¹ = ‖b‖*R/‖a‖ := by
  have hx := div_pos (mul_pos (norm_pos_iff.mpr hb) hR) (norm_pos_iff.mpr ha)
  rw [trialTime,← Real.rpow_mul hx.le,mul_inv_cancel₀ hα.ne',Real.rpow_one]

theorem trialTime_scale (hk : 0 < k) (hn : m+n=k+1)
    (he : a^n = ((n:ℂ)/k)^k*P.eval t) (hR : 0 < R) (b : ℂ) :
    trialTime (collisionExponent k m) a R b =
      collisionScale k m P t b * (R^(collisionExponent k m)/collisionExponent k m) := by
  rw [trialTime,Real.div_rpow (mul_nonneg (norm_nonneg _) hR.le) (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) hR.le,cancelled_norm hk hn he,collisionScale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem trialTime_tail (hα : 0 < α) (ha : a ≠ 0) (hR : 0 < R) (hb : b ≠ 0) :
    ‖b‖*(trialTime α a R b)^(1-α⁻¹) = trialTime α a R b * (‖a‖/R) := by
  rw [Real.rpow_sub (trialTime_pos α ha hR hb),Real.rpow_one,trialTime_normalization hα ha hR hb]
  have ha' := norm_ne_zero_iff.mpr ha
  have hb' := norm_ne_zero_iff.mpr hb
  field_simp

end HeunSpectralTrees.Geometry
