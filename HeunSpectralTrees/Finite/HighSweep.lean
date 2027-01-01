module

public import HeunSpectralTrees.Finite.HighOrigin
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Differentiation of the angular average on a moving interval -/

namespace HeunSpectralTrees.Finite.High

open MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

def oscillation (a t : ℝ) := Complex.exp (-Complex.I * (↑(2*π*a*t) : ℂ))

def average (a : ℝ) := ∫ t in (0:ℝ)..1, oscillation a t

def variation (a t : ℝ) := -Complex.I*(↑(2*π*t) : ℂ)*oscillation a t

theorem variation_bound {t : ℝ} (h : t ∈ Ioc (0:ℝ) 1) (a : ℝ) :
    ‖variation a t‖ ≤ 2*π := by
  have hs := h.1
  unfold variation oscillation
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),neg_mul,mul_comm Complex.I,← neg_mul,
    ← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,mul_one]
  exact mul_le_of_le_one_right (by positivity) h.2

theorem oscillation_derivative (a t : ℝ) :
    HasDerivAt (fun x => oscillation x t) (variation a t) a := by
  have h := ((((hasDerivAt_id' a).const_mul (2*π)).mul_const t).ofReal_comp.const_mul
    (-Complex.I)).cexp
  convert h using 1
  · rfl
  unfold variation oscillation
  simp
  exact mul_comm _ _

theorem average_derivative (a : ℝ) :
    HasDerivAt average (∫ t in (0:ℝ)..1, variation a t) a := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hc (x : ℝ) : Continuous (oscillation x) := by unfold oscillation; fun_prop
  have hd (x : ℝ) : Continuous (variation x) := by unfold variation; fun_prop
  have h : HasDerivAt (fun y => ∫ t, oscillation y t ∂μ) (∫ t, variation a t ∂μ) a := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := oscillation) (F' := variation) (bound := fun _ => 2*π)
      (x₀ := a) (s := univ) univ_mem
      (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
      ((hc a).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hd a).aestronglyMeasurable ?_ ?_ ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact fun x _ => variation_bound ht x
    · exact (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    · exact ae_of_all _ fun t x _ => oscillation_derivative x t
  unfold average
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h

def drift (a v : ℝ) (w : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, (↑(v-w (2*π*a*t)):ℂ)*oscillation a t

theorem moving_derivative {a : ℝ → ℝ} {s t : ℝ} (v : ℝ) (w : ℝ → ℝ)
    (ha : HasDerivAt a (-s*a t) t)
    (hw : ∀ y ∈ Icc (0:ℝ) 1, w (2*π*a t*y) = s*(2*π*a t*y)) :
    HasDerivAt (fun x => average (a x))
      (Complex.I*((v:ℂ)*average (a t)-drift (a t) v w)) t := by
  have h := (average_derivative (a t)).scomp t ha
  have hc : Continuous (oscillation (a t)) := by unfold oscillation; fun_prop
  have hd : drift (a t) v w =
      ∫ y in (0:ℝ)..1, (↑(v-s*(2*π*a t*y)):ℂ)*oscillation (a t) y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hw y (by simpa [uIcc_of_le zero_le_one] using hy)]
  convert h using 1
  · rfl
  have h₁ : Continuous (fun y => (v:ℂ)*oscillation (a t) y) := by fun_prop
  have h₂ : Continuous (fun y => (↑(v-s*(2*π*a t*y)):ℂ)*oscillation (a t) y) := by fun_prop
  rw [hd,average,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    ← intervalIntegral.integral_const_mul,Complex.real_smul,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  unfold variation
  push_cast
  ring

end
end HeunSpectralTrees.Finite.High
