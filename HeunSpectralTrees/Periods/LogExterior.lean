module

public import HeunSpectralTrees.Periods.Potential
public import HeunSpectralTrees.Periods.Mass
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic potentials determined by a Cauchy germ

On a common compact set with connected complement the two potentials have
equal derivatives off the set. Total mass and the normalization at infinity
then determine the constant of integration.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Filter Bornology Set
open scoped Topology

variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem log_potential_asymptotic (hμ : IsCompact μ.support) :
    Tendsto (fun z : ℂ => (∫ x, Real.log ‖z - x‖ ∂μ) - μ.real univ * Real.log ‖z‖)
      (cobounded ℂ) (𝓝 0) := by
  let F := fun z x : ℂ => Real.log ‖1 - x * z⁻¹‖
  have hm (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    (measurable_const.sub (measurable_id.mul measurable_const)).norm.log.aestronglyMeasurable
  obtain ⟨R, hr⟩ := hμ.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hb : ∀ᶠ z in cobounded ℂ, ∀ᵐ x ∂μ, ‖F z x‖ ≤ Real.log 2 := by
    filter_upwards [eventually_cobounded_le_norm (2 * R + 1)] with z hz
    filter_upwards [Measure.support_mem_ae] with x hx
    have hx' : ‖x‖ ≤ R := hr x hx
    have hz' : 0 < ‖z‖ := by linarith [norm_nonneg x]
    have hl : ‖x * z⁻¹‖ ≤ (2 : ℝ)⁻¹ := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hz']
      linarith
    have hn : (2 : ℝ)⁻¹ ≤ ‖1 - x * z⁻¹‖ := by
      have hh := norm_sub_norm_le (1 : ℂ) (x * z⁻¹)
      rw [norm_one] at hh
      linarith
    have hu : ‖1 - x * z⁻¹‖ ≤ 2 := by
      have hh := norm_sub_le (1 : ℂ) (x * z⁻¹)
      rw [norm_one] at hh
      linarith
    rw [Real.norm_eq_abs, abs_le, ← Real.log_inv]
    exact ⟨Real.log_le_log (by norm_num) hn,
      Real.log_le_log ((by norm_num : 0 < (2 : ℝ)⁻¹).trans_le hn) hu⟩
  have hl (x : ℂ) : Tendsto (fun z => F z x) (cobounded ℂ) (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub
      ((tendsto_const_nhds (x := x)).mul (tendsto_inv₀_cobounded (α := ℂ)))
    rw [mul_zero, sub_zero] at ht
    simpa only [norm_one, Real.log_one] using ht.norm.log (by simp)
  have : (cobounded ℂ).IsCountablyGenerated := by
    rw [← comap_norm_atTop]
    infer_instance
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (f := fun _ : ℂ => (0 : ℝ)) (F := F)
    (fun _ => Real.log 2) (Eventually.of_forall hm) hb (integrable_const _) (Eventually.of_forall hl)
  rw [integral_zero] at ht
  apply ht.congr'
  have hs : ∀ᶠ z in cobounded ℂ, z ∉ μ.support := by
    rw [Metric.cobounded_eq_cocompact]
    exact hμ.compl_mem_cocompact
  filter_upwards [hs, eventually_ne_cobounded 0] with z hz h0
  rw [← smul_eq_mul, ← integral_const, ← integral_sub (log_distance_integrable hμ hz)
    (integrable_const _)]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  have hn : z - x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hz hx)
  dsimp only [F]
  rw [show (1 : ℂ) - x * z⁻¹ = (z - x) / z by field_simp, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr h0)]

theorem potential_eq_of_germ {T : Set ℂ} (ht : IsCompact T)
    (hc : IsPreconnected Tᶜ) (hμ : μ.support ⊆ T) (hν : ν.support ⊆ T)
    (he : ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν) :
    ∀ z : ℂ, z ∉ T → (∫ x, Real.log ‖z - x‖ ∂μ) = ∫ x, Real.log ‖z - x‖ ∂ν := by
  have hm := ht.of_isClosed_subset μ.isClosed_support hμ
  have hn := ht.of_isClosed_subset ν.isClosed_support hν
  have dm (z : ℂ) (hz : z ∈ Tᶜ) := potential_derivative hm (show z ∉ μ.support from fun h => hz (hμ h))
  have dn (z : ℂ) (hz : z ∈ Tᶜ) := potential_derivative hn (show z ∉ ν.support from fun h => hz (hν h))
  obtain ⟨a, ha⟩ := ht.isClosed.isOpen_compl.exists_eq_add_of_fderiv_eq (𝕜 := ℝ) hc
    (f := fun z : ℂ => ∫ x, Real.log ‖z - x‖ ∂μ) (g := fun z : ℂ => ∫ x, Real.log ‖z - x‖ ∂ν)
    (fun z hz => (dm z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (dn z hz).differentiableAt.differentiableWithinAt) (by
      intro z hz
      rw [(dm z hz).fderiv, (dn z hz).fderiv, cauchy_eq_of_germ ht hc hμ hν he z hz])
  have he' : μ.real univ = ν.real univ := congrArg ENNReal.toReal (cauchy_mass_eq hm hn he)
  have hl := (log_potential_asymptotic hn).add (tendsto_const_nhds (x := a))
  rw [zero_add] at hl
  have ha' : a = 0 := by
    apply tendsto_nhds_unique _ (log_potential_asymptotic hm)
    apply hl.congr'
    rw [Metric.cobounded_eq_cocompact]
    filter_upwards [ht.compl_mem_cocompact] with z hz
    have hx := ha hz
    dsimp only at hx
    rw [hx, he']
    abel
  intro z hz
  simpa only [ha', add_zero] using ha (show z ∈ Tᶜ from hz)

end HeunSpectralTrees.Periods
