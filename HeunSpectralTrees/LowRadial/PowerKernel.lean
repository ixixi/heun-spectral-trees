module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/-! # A power singularity with moving centre -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set intervalIntegral
noncomputable section

variable {a y : ℝ}

def powerKernel (a y t : ℝ) := |t-y| ^ a

theorem kernel_left (hy : 0 ≤ y) :
    EqOn (powerKernel a y) (fun t => (y-t)^a) (uIcc 0 y) := by
  rw [uIcc_of_le hy]
  intro t ht
  simp only [powerKernel,abs_sub_comm t y,abs_of_nonneg (sub_nonneg.mpr ht.2)]

theorem kernel_right (hy : y ≤ 1) :
    EqOn (powerKernel a y) (fun t => (t-y)^a) (uIcc y 1) := by
  rw [uIcc_of_le hy]
  intro t ht
  simp only [powerKernel,abs_of_nonneg (sub_nonneg.mpr ht.1)]

theorem split_kernel (ha : -1 < a) (hy : y ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (powerKernel a y) volume 0 y ∧
    IntervalIntegrable (powerKernel a y) volume y 1 := by
  have hl : IntervalIntegrable (fun t => (y-t)^a) volume 0 y := by
    simpa using (intervalIntegrable_rpow' ha (a := y) (b := 0)).comp_sub_left y
  have hr : IntervalIntegrable (fun t => (t-y)^a) volume y 1 := by
    simpa using (intervalIntegrable_rpow' ha (a := 0) (b := 1-y)).comp_sub_right y
  exact ⟨hl.congr_uIoo ((kernel_left hy.1).symm.mono uIoo_subset_uIcc_self),
    hr.congr_uIoo ((kernel_right hy.2).symm.mono uIoo_subset_uIcc_self)⟩

theorem kernel_integrable (ha : -1 < a) (hy : y ∈ Icc (0:ℝ) 1) :
    IntegrableOn (powerKernel a y) (Ioo 0 1) := by
  obtain ⟨hl,hr⟩ := split_kernel ha hy
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hl.trans hr)

theorem kernel_integral (ha : -1 < a) (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioo (0:ℝ) 1, powerKernel a y t) =
      (y^(a+1)+(1-y)^(a+1))/(a+1) := by
  obtain ⟨hl,hr⟩ := split_kernel ha hy
  rw [← integral_Ioc_eq_integral_Ioo,← integral_of_le zero_le_one,
    ← integral_add_adjacent_intervals hl hr,integral_congr (kernel_left hy.1),
    integral_congr (kernel_right hy.2),integral_comp_sub_left (fun t => t^a),
    integral_comp_sub_right (fun t => t^a),integral_rpow (Or.inl ha),integral_rpow (Or.inl ha)]
  rw [sub_self,sub_zero,Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero,sub_zero,add_div]

theorem kernel_continuous (ha : -1 < a) :
    ContinuousOn (fun y => ∫ t in Ioo (0:ℝ) 1, powerKernel a y t) (Icc 0 1) := by
  have hs : 0 < a+1 := by linarith
  refine ContinuousOn.congr (f := fun y => (y^(a+1)+(1-y)^(a+1))/(a+1)) ?_ ?_
  · fun_prop (disch := positivity)
  · exact fun _ hy => kernel_integral ha hy

end
end HeunSpectralTrees.LowRadial
