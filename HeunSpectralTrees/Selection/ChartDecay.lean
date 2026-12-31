module

public import HeunSpectralTrees.Selection.ChartKernel
import Mathlib.Tactic.Linarith

/-!
# Dominating functions and pointwise limits for the regularizations
-/

@[expose] public noncomputable section

open Filter Topology Complex
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {δ : ℝ} {z : ℂ}

theorem regField_bound (hδ : 0 < δ) (z : ℂ) : ‖regField δ z‖ ≤ ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [regField,hz]
  rw [regField, norm_smul, norm_conj, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr (regSquare_pos hδ z)), ← div_eq_inv_mul, ← one_div,
    div_le_div_iff₀ (regSquare_pos hδ z) (norm_pos_iff.mpr hz),
    one_mul,regSquare,normSq_eq_norm_sq,← sq]
  exact le_add_of_nonneg_right hδ.le

theorem regPotential_bound (hδ : 0 < δ) (hd : δ ≤ 1) (hz : z ≠ 0) :
    ‖regPotential δ z‖ ≤ ‖z‖^2 + 1 + ‖Real.log ‖z‖‖ := by
  have hp := regSquare_pos hδ z
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_log (pow_pos (norm_pos_iff.mpr hz) 2)
    (show ‖z‖^2 ≤ regSquare δ z by
      rw [regSquare,normSq_eq_norm_sq]; exact le_add_of_nonneg_right hδ.le)
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  have he : regSquare δ z = ‖z‖^2 + δ := by rw [regSquare,normSq_eq_norm_sq]
  rw [regPotential,Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  constructor
  · linarith [neg_le_abs (Real.log ‖z‖),sq_nonneg ‖z‖]
  · linarith [abs_nonneg (Real.log ‖z‖),sq_nonneg ‖z‖]

theorem regPotential_limit (hz : z ≠ 0) :
    Tendsto (fun δ : ℝ ↦ regPotential δ z) (𝓝 0) (𝓝 (Real.log ‖z‖)) := by
  have hc : ContinuousAt (fun δ : ℝ ↦ regPotential δ z) 0 := by
    unfold regPotential regSquare
    have hn : normSq z + 0 ≠ 0 := by simpa using (normSq_pos.mpr hz).ne'
    exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log hn)
  simpa only [regPotential,regSquare,add_zero,normSq_eq_norm_sq,Real.log_pow,Nat.cast_ofNat,
    inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] using hc.tendsto

theorem regField_limit (hz : z ≠ 0) :
    Tendsto (fun δ : ℝ ↦ regField δ z) (𝓝 0) (𝓝 (1/z)) := by
  have hc : ContinuousAt (fun δ : ℝ ↦ regField δ z) 0 := by
    unfold regField regSquare
    have hn : normSq z + 0 ≠ 0 := by simpa using (normSq_pos.mpr hz).ne'
    exact ((continuousAt_const.add continuousAt_id).inv₀ hn).smul continuousAt_const
  have he : regField 0 z = 1/z := by
    rw [regField,regSquare,add_zero,real_smul,ofReal_inv,← mul_conj,eq_div_iff hz,
      mul_assoc,mul_comm (conj z) z, inv_mul_cancel₀ (mul_ne_zero hz ((map_ne_zero _).mpr hz))]
  exact he ▸ hc.tendsto

end HeunSpectralTrees.Selection
