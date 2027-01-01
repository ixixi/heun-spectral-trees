module

public import HeunSpectralTrees.Finite.LowShore
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! # Boundary area on a line, with the primitive normalized at infinity -/

namespace HeunSpectralTrees.Finite.Low

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

def tipValue (f : ℝ → ℂ) := -(∫ x, f x)

def shorePrimitive (f : ℝ → ℂ) (t : ℝ) := -(∫ x in Ioi t, f x)

def shoreFlux (f : ℝ → ℂ) := ∫ x, conj (shorePrimitive f x) * f x

variable {f g : ℝ → ℂ}

theorem primitive_Iic (hf : Integrable f) (t : ℝ) :
    shorePrimitive f t = tipValue f + ∫ x in Iic t, f x := by
  have h := intervalIntegral.integral_Iic_add_Ioi (hf.integrableOn (s := Iic t)) hf.integrableOn
  rw [shorePrimitive,tipValue,← h]
  ring

theorem primitive_continuous (hf : Integrable f) : Continuous (shorePrimitive f) := by
  have h : shorePrimitive f = fun t =>
      (∫ x in (0:ℝ)..t, f x) - ∫ x in Ioi (0:ℝ), f x := by
    funext t
    rw [shorePrimitive,← intervalIntegral.integral_Ioi_sub_Ioi' hf.integrableOn hf.integrableOn]
    ring
  rw [h]
  exact (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0).sub
    continuous_const

theorem primitive_norm (hf : Integrable f) (t : ℝ) :
    ‖shorePrimitive f t‖ ≤ ∫ x, ‖f x‖ := by
  rw [shorePrimitive,norm_neg]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _))

theorem flux_integrable (hf : Integrable f) :
    Integrable (fun x => conj (shorePrimitive f x) * f x) := by
  have h : Continuous (fun x => conj (shorePrimitive f x)) := by
    exact continuous_conj.comp (primitive_continuous hf)
  refine (hf.norm.const_mul (∫ x, ‖f x‖)).mono'
    (h.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,norm_conj]
  exact mul_le_mul_of_nonneg_right (primitive_norm hf x) (norm_nonneg _)

theorem flux_split (hf : Integrable f) (t : ℝ) :
    shoreFlux f = (∫ x in Iic t, conj (shorePrimitive f x)*f x) +
      (∫ x in Ioi t, conj (shorePrimitive f x)*f x) :=
  (intervalIntegral.integral_Iic_add_Ioi (flux_integrable hf).integrableOn
    (flux_integrable hf).integrableOn).symm

theorem primitive_congr {a : ℝ} (he : ∀ x > a, g x = f x) {t : ℝ} (ht : a ≤ t) :
    shorePrimitive g t = shorePrimitive f t := by
  unfold shorePrimitive
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => he x (ht.trans_lt hx)

theorem prefix_scale {a : ℝ} {w : ℂ} (he : ∀ x < a, g x = w*f x) {t : ℝ} (ht : t ≤ a) :
    (∫ x in Iic t, g x) = w * ∫ x in Iic t, f x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (volume.ae_ne t)] with x hx hxt
  exact he x ((lt_of_le_of_ne hx hxt).trans_le ht)

end
end HeunSpectralTrees.Finite.Low
