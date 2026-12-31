module

public import HeunSpectralTrees.Geometry.InnerConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the real constants in the two far-field formulas -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory
variable {k m : ℕ} {F B : ℂ → ℂ} {R : ℝ} {c : ℂ}

theorem power_constant (hk : 0 < k) (hm : m < k)
    (ha : collisionExponent k m < 1)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hB : AnalyticAt ℂ B 0)
    (hR : 1 < R)
    (hc : ∀ z ∈ exteriorSlit R, F z = innerPowerMain (collisionExponent k m) B z + c) :
    IntegrableOn (innerDefect k m) (Ioi 1) ∧ c = -(innerConstant k m : ℂ) := by
  let a := collisionExponent k m
  have h₁ : Tendsto (fun x : ℝ => x ^ (a-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using! tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  have h₂ : Tendsto (fun x : ℝ => ↑(x^a / a : ℝ) - F x) atTop (𝓝 (-c)) := by
    have h := (((Complex.continuous_ofReal.tendsto _).comp h₁).mul (inner_far_tendsto hB)).neg.sub_const c
    rw [Complex.ofReal_zero,zero_mul,neg_zero,zero_sub] at h
    refine h.congr' ?_
    filter_upwards [inner_far_real hR] with x hx
    have hp := (zero_lt_one.trans hx.2).le
    dsimp only [Function.comp_def,a]
    rw [hc _ hx.1,innerPowerMain,Complex.ofReal_div,Complex.ofReal_cpow hp,Complex.ofReal_cpow hp,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have h₃ : Tendsto (fun x : ℝ => 1 / a + ∫ t in (1:ℝ)..x, innerDefect k m t) atTop (𝓝 (-c).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp h₂).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    rw [Function.comp_apply,Complex.sub_re,Complex.ofReal_re]
    exact inner_defect_integral hk hm hF h₀ hx
  obtain ⟨hi,he⟩ := identify_innerConstant h₃
  have h₄ : (-c).im = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (Complex.continuous_im.continuousAt.tendsto.comp h₂) tendsto_const_nhds ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    rw [Function.comp_apply,Complex.sub_im,inner_positive hF h₀ hx,
      Complex.ofReal_im,Complex.ofReal_im,sub_zero]
  exact ⟨hi,neg_eq_iff_eq_neg.mp (Complex.ext
    (by rw [Complex.ofReal_re,he]) (by rw [Complex.ofReal_im,h₄]))⟩

theorem log_constant
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hB : AnalyticAt ℂ B 0)
    (hb : B 0 = 0) (hR : 1 < R)
    (hc : ∀ z ∈ exteriorSlit R, F z = innerLogMain k B z + c) :
    c = (c.re : ℂ) := by
  have hl := (inner_far_tendsto hB).add_const c
  rw [hb,zero_add] at hl
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im]
  refine tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_im.continuousAt.tendsto.comp hl) tendsto_const_nhds ?_
  filter_upwards [inner_far_real hR] with x hx
  have he := hc x hx.1
  rw [innerLogMain,add_assoc,inner_positive hF h₀ hx.2,← Complex.ofReal_log (zero_lt_one.trans hx.2).le,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_sub] at he
  rw [Function.comp_apply,eq_sub_of_add_eq' he.symm,Complex.sub_im,
    Complex.ofReal_im,Complex.ofReal_im,sub_zero]

end HeunSpectralTrees.Geometry
