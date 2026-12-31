module

public import HeunSpectralTrees.Geometry.InnerPositive
public import HeunSpectralTrees.Geometry.FarExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real normalization of the constants in the expansion at infinity -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory

variable {k m : ℕ} {F B : ℂ → ℂ} {R : ℝ} {c : ℂ}

def innerConstant (k m : ℕ) : ℝ :=
  1 / collisionExponent k m + ∫ t in Ioi (1:ℝ), innerDefect k m t

theorem innerConstant_pos (hk : 0 < k) (hm : m < k) :
    0 < innerConstant k m := by
  unfold innerConstant
  apply add_pos_of_pos_of_nonneg (one_div_pos.mpr (collisionExponent_pos hk hm))
  exact setIntegral_nonneg measurableSet_Ioi (fun t ht => innerDefect_nonneg _ _ (le_of_lt ht))

theorem identify_innerConstant {d : ℝ}
    (h : Tendsto (fun x => 1 / collisionExponent k m + ∫ t in (1:ℝ)..x, innerDefect k m t)
      atTop (𝓝 d)) :
    IntegrableOn (innerDefect k m) (Ioi 1) ∧ innerConstant k m = d := by
  have hi : IntegrableOn (innerDefect k m) (Ioi 1) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      (d - 1 / collisionExponent k m) 1 (fun x => ?_) tendsto_id ?_
    · exact ((innerRealForm_continuous k m).2.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    · refine (h.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      dsimp only [id]
      rw [add_sub_cancel_left]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx]
      exact fun t ht => (Real.norm_of_nonneg (innerDefect_nonneg _ _ ht.1)).symm
  exact ⟨hi,tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id).const_add _) h⟩

theorem inner_far_real (hR : 1 < R) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ exteriorSlit R ∧ 1 < x := by
  filter_upwards [eventually_gt_atTop R] with x hx
  have hp := zero_lt_one.trans (hR.trans hx)
  exact ⟨⟨by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]; exact hx,Or.inl hp⟩,
    hR.trans hx⟩

theorem inner_far_tendsto (hB : AnalyticAt ℂ B 0) :
    Tendsto (fun x : ℝ => B (x:ℂ)⁻¹) atTop (𝓝 (B 0)) := by
  refine hB.continuousAt.tendsto.comp ?_
  simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using!
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero

end HeunSpectralTrees.Geometry
