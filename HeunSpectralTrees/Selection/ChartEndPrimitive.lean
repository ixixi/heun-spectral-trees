module

public import HeunSpectralTrees.Selection.DiskLimit
public import HeunSpectralTrees.Selection.ChartEndField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exterior logarithmic primitive has the normalized derivative
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Bornology
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {μ : ProbabilityMeasure ℂ} {r : ℝ}

theorem integrable_cauchy_off_support (hs : IsCompact (μ : Measure ℂ).support)
    (hz : z ∉ (μ : Measure ℂ).support) :
    Integrable (fun x ↦ 1 / (z-x)) (μ : Measure ℂ) := by
  have hc : ContinuousOn (fun x ↦ 1 / (z-x)) (μ : Measure ℂ).support :=
    continuousOn_const.div (continuous_const.sub continuous_id').continuousOn
      fun x hx ↦ sub_ne_zero.mpr (show z ≠ x from fun he ↦ hz (he.symm ▸ hx))
  have hi := hc.integrableOn_compact (μ := (μ : Measure ℂ)) hs
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem
    (s := (μ : Measure ℂ).support) (μ : Measure ℂ).support_mem_ae] at hi

theorem auxiliary_primitive_deriv (hQ : Q.Monic)
    (hs : IsCompact (μ : Measure ℂ).support) (hz : z ∉ (μ : Measure ℂ).support)
    (hμ : (μ : Measure ℂ) (closedBall 0 r⁻¹)ᶜ = 0)
    (hr : ‖z⁻¹‖ < r) (hz₀ : z ≠ 0)
    (he : z * cauchy μ z = endFactor k Q t z⁻¹) :
    HasDerivAt (fun x ↦ -diskPrimitive μ x) (dslope (endFactor k Q t) 0 z⁻¹) z⁻¹ := by
  have hi := integrable_cauchy_off_support hs hz
  have hd := (hasDerivAt_diskPrimitive hμ hr).neg
  rw [dslope_of_ne _ (inv_ne_zero hz₀),slope_def_field,endFactor_zero k hQ t,sub_zero,← he]
  convert! hd using 1
  have h1 : (1:ℂ) = ∫ _x : ℂ, (1:ℂ) ∂(μ : Measure ℂ) := by simp
  rw [cauchy,← integral_const_mul, sub_eq_add_neg]
  calc
    _ = ((∫ x, z * (1/(z-x)) ∂(μ : Measure ℂ)) -
        (∫ _x : ℂ, (1:ℂ) ∂(μ : Measure ℂ))) / z⁻¹ := by rw [← h1,sub_eq_add_neg]
    _ = _ := by
      rw [← integral_sub (hi.const_mul z) (integrable_const _),← integral_div,← integral_neg]
      apply integral_congr_ae
      filter_upwards [(μ : Measure ℂ).support_mem_ae] with x hx
      have hx₀ : z-x ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (h.symm ▸ hx)
      have h : 1-z⁻¹*x = (z-x)/z := by field_simp
      rw [h]
      field_simp
      ring

end HeunSpectralTrees.Selection
