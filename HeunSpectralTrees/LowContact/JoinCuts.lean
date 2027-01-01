module

public import HeunSpectralTrees.LowContact.RawCut
public import HeunSpectralTrees.Finite.LowBypass

@[expose] public section

/-! # Splitting and joining a cut at an interior parameter -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {d : ℝ} {f g : ℝ → ℂ}

theorem cut_add (hd : d ∈ core) (hf : IntegrableOn f core) :
    (∫ t in core, f t) = (∫ t in Ioo (0:ℝ) d, f t) + (∫ t in Ioo d 1, f t) := by
  have h₁ := hf.mono_set (Ioo_subset_Ioo_right hd.2.le)
  have h₂ := hf.mono_set (Ioo_subset_Ioo_left hd.1.le)
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.1.le).mpr h₁)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.2.le).mpr h₂)
  rw [intervalIntegral.integral_of_le hd.1.le,intervalIntegral.integral_of_le hd.2.le,
    intervalIntegral.integral_of_le zero_le_one] at he
  simp only [integral_Ioc_eq_integral_Ioo] at he
  exact he.symm

theorem cut_scaled (hd : 0 < d) (he : ∀ t ∈ core, (d:ℂ)*f (d*t) = g t) :
    (∫ t in Ioo (0:ℝ) d, f t) = ∫ t in core, g t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1) f d
  rw [mul_zero,mul_one,Complex.real_smul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hd.le,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  rw [← h,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo he

theorem cut_change (k : ℕ) (hd : d ∈ core) (hf : IntegrableOn f core)
    (hg : IntegrableOn g core) (he : ∀ t ∈ Ioo (0:ℝ) d, f t = g t)
    (hh : ∀ t ∈ Ioo d 1, f t = phase k 2 * g t) :
    (∫ t in core, f t) = bypass k true (∫ t in Ioo (0:ℝ) d, f t) (∫ t in core, g t) := by
  have he' := setIntegral_congr_fun (μ := volume) measurableSet_Ioo he
  have hh' := setIntegral_congr_fun (μ := volume) measurableSet_Ioo hh
  rw [integral_const_mul] at hh'
  rw [cut_add hd hf,cut_add hd hg,he',hh',bypass,ite_eq_left rfl,add_sub_cancel_left]

end Broken
end HeunSpectralTrees.LowContact.Motion
