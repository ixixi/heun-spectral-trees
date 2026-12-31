module

public import HeunSpectralTrees.Geometry.PolarTrial
public import HeunSpectralTrees.Geometry.FarNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform correction to the cost of a long inner segment -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open Real
variable {k m : ℕ}

theorem inner_polar_limit (hk : 0 < k) (hm : m < k)
    (ha : collisionExponent k m < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ θ ∈ Icc (-π) π,
      |innerDistance k m 1 ((R:ℂ)*phase θ) -
        (R ^ collisionExponent k m / collisionExponent k m -
          innerConstant k m * cos (collisionExponent k m*θ))| < ε := by
  let a := collisionExponent k m
  let D := innerConstant k m
  have hD : 0 < D := innerConstant_pos hk hm
  have hp : 0 < a := collisionExponent_pos hk hm
  obtain ⟨C,_,hc⟩ := inner_polar_estimate hk hm ha
  have ht : Tendsto (fun R : ℝ => C*R^(a-1)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using! (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul C
  have hx : Tendsto (fun R : ℝ => R^a/a) atTop atTop :=
    (tendsto_rpow_atTop hp).atTop_div_const hp
  have hu := hx.const_div_atTop (2*D^2)
  filter_upwards [hc,hx.eventually (eventually_ge_atTop (2*D)),
    ht.eventually (gt_mem_nhds (half_pos he)),hu.eventually (gt_mem_nhds (half_pos he))]
    with R hR hR' h₁ h₂ θ hθ
  have h₃ := far_norm_error ((mul_pos (show (0:ℝ) < 2 by norm_num) hD).trans_le hR')
    hD.le hR' (a*θ)
  have h₄ := (hR θ hθ).trans_lt h₁
  change |innerDistance k m 1 ((R:ℂ)*phase θ) - ‖polarPower a R θ - D‖| < _ at h₄
  have h₅ : |‖polarPower a R θ - D‖ - (R^a/a-D*cos (a*θ))| < ε/2 := h₃.trans_lt h₂
  apply (abs_sub_le _ ‖polarPower a R θ - D‖ _).trans_lt
  exact (add_lt_add h₄ h₅).trans_eq (add_halves ε)

end HeunSpectralTrees.Geometry
