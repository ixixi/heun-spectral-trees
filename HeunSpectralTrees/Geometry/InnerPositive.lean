module

public import HeunSpectralTrees.Geometry.InnerPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluation of the primitive on the positive real ray -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

open MeasureTheory

variable {k m : ℕ} {F : ℂ → ℂ} {x : ℝ}

def innerRealForm (k m : ℕ) (x : ℝ) : ℝ :=
  (1-x⁻¹) ^ (1/(k:ℝ)) * x^(collisionExponent k m - 1)

def innerDefect (k m : ℕ) (x : ℝ) : ℝ :=
  x^(collisionExponent k m - 1) * (1 - (1-x⁻¹) ^ (1/(k:ℝ)))

theorem positive_innerSlit (hx : 1 < x) : (x:ℂ) ∈ innerSlit := by
  left
  rw [Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  exact sub_pos.mpr hx

theorem innerRealForm_eq (k m : ℕ) (hx : 1 ≤ x) :
    (innerRealForm k m x:ℂ) = innerForm k m x := by
  have hx' := zero_le_one.trans hx
  have h₁ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)
  rw [innerRealForm,Complex.ofReal_mul,Complex.ofReal_cpow h₁,Complex.ofReal_cpow hx',
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div,innerForm]

theorem innerDefect_nonneg (k m : ℕ) (hx : 1 ≤ x) : 0 ≤ innerDefect k m x := by
  have hx' := zero_le_one.trans hx
  apply mul_nonneg (Real.rpow_nonneg hx' _)
  exact sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx))
    (sub_le_self _ (inv_nonneg.mpr hx')) (by positivity))

theorem innerRealForm_continuous (k m : ℕ) :
    ContinuousOn (innerRealForm k m) (Ici 1) ∧ ContinuousOn (innerDefect k m) (Ici 1) := by
  have h₁ : ContinuousOn (fun x : ℝ => (1-x⁻¹)^(1/(k:ℝ))) (Ici 1) :=
    (continuousOn_const.sub (continuousOn_id.inv₀
      (fun _ hx => (zero_lt_one.trans_le hx).ne'))).rpow_const (fun _ _ => Or.inr (by positivity))
  have h₂ : ContinuousOn (fun x : ℝ => x^(collisionExponent k m-1)) (Ici 1) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (zero_lt_one.trans_le hx).ne')
  exact ⟨h₁.mul h₂,h₂.mul (continuousOn_const.sub h₁)⟩

theorem inner_positive (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hx : 1 < x) :
    F x = ↑(∫ t in (1:ℝ)..x, innerRealForm k m t) := by
  have h₁ : Tendsto Complex.ofReal (𝓝[>] 1) (𝓝[innerSlit] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    · filter_upwards [self_mem_nhdsWithin] with _ ht using positive_innerSlit ht
  have hc : ContinuousOn (innerRealForm k m) (Icc 1 x) := (innerRealForm_continuous k m).1.mono Icc_subset_Ici_self
  have hi := (Complex.continuous_ofReal.comp_continuousOn hc).intervalIntegrable_of_Icc (μ := volume) hx.le
  have hd (t) (ht : t ∈ Ioo 1 x) : HasDerivAt (fun r : ℝ => F r) (innerRealForm k m t:ℂ) t := by
    rw [innerRealForm_eq _ _ ht.1.le]
    exact (hF _ (positive_innerSlit ht.1)).comp_ofReal
  have ht := ((hF _ (positive_innerSlit hx)).comp_ofReal.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Iio x))
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx hd hi (h₀.comp h₁) ht
  rw [intervalIntegral.integral_ofReal,sub_zero] at h₂
  exact h₂.symm

theorem inner_defect_integral (hk : 0 < k) (hm : m < k)
    (hF : ∀ z ∈ innerSlit, HasDerivAt F (innerForm k m z) z)
    (h₀ : Tendsto F (𝓝[innerSlit] 1) (𝓝 0)) (hx : 1 < x) :
    x ^ collisionExponent k m / collisionExponent k m - (F x).re =
      1 / collisionExponent k m + ∫ t in (1:ℝ)..x, innerDefect k m t := by
  have hp := collisionExponent_pos hk hm
  have hpow : ContinuousOn (fun t : ℝ => t^(collisionExponent k m-1)) (Icc 1 x) :=
    continuousOn_id.rpow_const (fun _ ht => Or.inl (zero_lt_one.trans_le ht.1).ne')
  have hi := ((innerRealForm_continuous k m).1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hx.le
  have he : innerDefect k m = fun t => t^(collisionExponent k m-1) - innerRealForm k m t := by
    funext t
    unfold innerDefect innerRealForm
    ring
  rw [inner_positive hF h₀ hx,Complex.ofReal_re,he,
    intervalIntegral.integral_sub (hpow.intervalIntegrable_of_Icc (μ := volume) hx.le) hi,
    integral_rpow (Or.inl (by linarith : -1 < collisionExponent k m-1)),sub_add_cancel,
    Real.one_rpow,sub_div]
  ring

end HeunSpectralTrees.Geometry
