module

public import HeunSpectralTrees.Periods.VerticalMoment
import Mathlib.Tactic.Linarith

/-! # The vertical quartic along the full open arm -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex
open scoped Topology

theorem quartic_arm_moments {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let Q := (X^4 + C I*X : ℂ[X])
    let t := I*x
    Q.eval t ≠ 0 ∧ ∃ γ δ, IsShortestRay 3 Q t γ ∧ IsShortestRay 3 Q t δ ∧ γ ≠ δ ∧
      (rayMoment γ t - rayMoment δ t).im = 0 := by
  let P := (X^4-X : ℂ[X])
  have hd : P.natDegree = 3+1 :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simp)).trans (by simp)
  have hm : P.Monic := (monic_X_pow 4).sub_of_left (by simp)
  have hQ : (P.scaleRoots I).Monic := (monic_scaleRoots_iff I).mpr hm
  have h₁ : ∀ z, (P.scaleRoots I).rootMultiplicity z < 3 := by
    intro z
    rw [← mul_inv_cancel_left₀ I_ne_zero z,rootMultiplicity_scaleRoots P
      (show IsLeftRegular I from fun _ _ h => mul_left_cancel₀ I_ne_zero h)]
    exact arm_multiplicity (by decide) rfl hm _
  have h₂ : (P.scaleRoots I).eval (I*x) ≠ 0 := by
    rw [scaleRoots_eval_mul,arm_eval (k := 3) (Q := P) rfl]
    have hp := pow_lt_one₀ hx.1.le hx.2 (by decide : (3:ℕ) ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ I_ne_zero) (mul_ne_zero
      (ofReal_ne_zero.mpr hx.1.ne') (sub_ne_zero.mpr (by exact_mod_cast hp.ne)))
  change (X^4+C I*X : ℂ[X]).eval (I*x) ≠ 0 ∧ _
  rw [← quartic_rotation]
  refine ⟨h₂,vertical_moments (by decide) (by rw [natDegree_scaleRoots,hd]) hQ h₁ h₂ ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hx.2))] with s hs hs'
  change 0 < s at hs
  change s < 1-x at hs'
  rw [← mul_add,← ofReal_add,quartic_rotation]
  exact vertical_arm _ ⟨(add_pos hx.1 hs).le,by linarith⟩

end HeunSpectralTrees.Periods
