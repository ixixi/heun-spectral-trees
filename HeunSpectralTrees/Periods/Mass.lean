module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mass from the exterior germ

A competing measure in Definition 1.2 is only assumed finite and positive.
Its mass is recovered from z times the transform, without normalization.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Bornology Set
open scoped Topology

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem cauchy_mass_limit (hμ : IsCompact μ.support) :
    Tendsto (fun z : ℂ => z * (∫ x, 1 / (z - x) ∂μ))
      (cobounded ℂ) (𝓝 (μ.real univ : ℂ)) := by
  let F := fun z x : ℂ => z * (1 / (z - x))
  have hm (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    (measurable_const.mul (measurable_const.div
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  obtain ⟨R, hr⟩ := hμ.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hb : ∀ᶠ z in cobounded ℂ, ∀ᵐ x ∂μ, ‖F z x‖ ≤ 2 := by
    filter_upwards [eventually_cobounded_le_norm (2 * R + 1)] with z hz
    filter_upwards [Measure.support_mem_ae] with x hx
    have hx' : ‖x‖ ≤ R := hr x hx
    have h := norm_sub_norm_le z x
    have h0 : 0 < ‖z - x‖ := by linarith [norm_nonneg x]
    dsimp [F]
    rw [← mul_div_assoc, mul_one, norm_div, div_le_iff₀ h0]
    linarith
  have hl (x : ℂ) : Tendsto (fun z => F z x) (cobounded ℂ) (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := x)).mul (tendsto_inv₀_cobounded (α := ℂ)))
    rw [mul_zero, sub_zero] at ht
    have hv := ht.inv₀ one_ne_zero
    rw [inv_one] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_ne_cobounded 0] with z hz
    dsimp [F]
    rw [show (1 : ℂ) - x * z⁻¹ = (z - x) / z by field_simp, inv_div]
    rw [← mul_div_assoc, mul_one]
  have : (cobounded ℂ).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (f := fun _ : ℂ => (1 : ℂ)) (F := F)
    (fun _ => 2) (Eventually.of_forall hm) hb (integrable_const _) (Eventually.of_forall hl)
  simpa only [F, integral_const_mul, integral_const, Complex.real_smul, mul_one] using ht

theorem cauchy_mass_eq (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (he : ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν) :
    μ univ = ν univ := by
  have hm := tendsto_nhds_unique (cauchy_mass_limit hμ)
    ((cauchy_mass_limit hν).congr' (he.mono fun z hz => congrArg (z * ·) hz.symm))
  have h : (μ univ).toReal = (ν univ).toReal := Complex.ofReal_injective hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), h, ENNReal.ofReal_toReal (measure_ne_top ν _)]

end HeunSpectralTrees.Periods

