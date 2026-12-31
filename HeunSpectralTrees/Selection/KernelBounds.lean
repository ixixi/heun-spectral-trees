module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Local integrability of the two planar kernels
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HeunSpectralTrees.Selection

theorem locallyIntegrable_invNorm :
    LocallyIntegrable (fun z : ℂ ↦ ‖z‖⁻¹) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by rw [Complex.finrank_real_complex]; norm_num)
    (by rw [Complex.finrank_real_complex]; norm_num) ?_ (by fun_prop)
  exact .of_forall fun z ↦ by simp [Real.rpow_neg_one]

theorem locallyIntegrable_cauchyKernel :
    LocallyIntegrable (fun z : ℂ ↦ 1 / z) volume := by
  refine locallyIntegrable_invNorm.mono (by fun_prop) ?_
  exact .of_forall fun z ↦ by simp

theorem log_norm_bound (z : ℂ) :
    ‖Real.log ‖z‖‖ ≤ ‖z‖ + ‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have hp' := inv_pos.mpr hp
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos hp'
  rw [Real.log_inv] at h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem locallyIntegrable_logKernel :
    LocallyIntegrable (fun z : ℂ ↦ Real.log ‖z‖) volume := by
  have h : LocallyIntegrable (fun z : ℂ ↦ ‖z‖) volume :=
    continuous_norm.locallyIntegrable
  refine (h.add locallyIntegrable_invNorm).mono (Real.measurable_log.comp measurable_norm).aestronglyMeasurable ?_
  exact .of_forall fun z ↦ (log_norm_bound z).trans (le_abs_self _)

end HeunSpectralTrees.Selection
