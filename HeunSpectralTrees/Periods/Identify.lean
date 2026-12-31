module

public import HeunSpectralTrees.Periods.LogExterior
public import HeunSpectralTrees.Periods.Support
public import HeunSpectralTrees.Periods.Line
public import HeunSpectralTrees.Selection.LogUniqueness

/-!
# Uniqueness on a common thin compact set

Equality of the exterior Cauchy germs is enough on such a set. In the
auxiliary test the common set is defined before either solution is chosen.
For a segment this argument also covers coincident endpoints.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open MeasureTheory Metric Polynomial Filter Bornology Set
open scoped Topology

variable {μ ν : Measure ℂ} {T : Set ℂ} {k : ℕ} {Q : ℂ[X]}

private theorem normalize_log_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hμ : μ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0)
    (hm : μ univ = ν univ)
    (he : ∀ᵐ z ∂volume, (∫ x, Real.log ‖z - x‖ ∂μ) = ∫ x, Real.log ‖z - x‖ ∂ν) :
    μ = ν := by
  by_cases hh : μ univ = 0
  · exact (Measure.measure_univ_eq_zero.mp hh).trans
      (Measure.measure_univ_eq_zero.mp (hm.symm.trans hh)).symm
  have hn := measure_ne_top μ univ
  let p : ProbabilityMeasure ℂ := ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hh hn]⟩⟩
  let q : ProbabilityMeasure ℂ := ⟨(μ univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ← hm, ENNReal.inv_mul_cancel hh hn]⟩⟩
  have hpq : p = q := by
    refine Selection.eq_of_ae_logKernel_eq (R := R) ?_ ?_ ?_
    · change ((μ univ)⁻¹ • μ) _ = 0
      rw [Measure.smul_apply, hμ, smul_zero]
    · change ((μ univ)⁻¹ • ν) _ = 0
      rw [Measure.smul_apply, hν, smul_zero]
    · filter_upwards [he] with z hz
      change (∫ x, Real.log ‖z - x‖ ∂(μ univ)⁻¹ • μ) =
        ∫ x, Real.log ‖z - x‖ ∂(μ univ)⁻¹ • ν
      rw [integral_smul_measure, integral_smul_measure, hz]
  have he' : (μ univ)⁻¹ • μ = (μ univ)⁻¹ • ν := congrArg ProbabilityMeasure.toMeasure hpq
  have hs := congrArg (fun x : Measure ℂ => μ univ • x) he'
  simpa only [smul_smul, ENNReal.mul_inv_cancel hh hn, one_smul] using hs

theorem measure_eq_of_germ [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ht : IsCompact T)
    (hc : IsPreconnected Tᶜ) (hz : volume T = 0) (hμ : μ.support ⊆ T) (hν : ν.support ⊆ T)
    (he : ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν) :
    μ = ν := by
  obtain ⟨R, hr⟩ := ht.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have hb : T ⊆ closedBall (0 : ℂ) R := fun x hx => mem_closedBall.mpr
    (by rw [dist_zero_right]; exact hr x hx)
  refine normalize_log_eq (R := R)
    (measure_mono_null (compl_subset_compl.mpr (hμ.trans hb)) μ.measure_compl_support)
    (measure_mono_null (compl_subset_compl.mpr (hν.trans hb)) ν.measure_compl_support)
    (cauchy_mass_eq (ht.of_isClosed_subset μ.isClosed_support hμ)
      (ht.of_isClosed_subset ν.isClosed_support hν) he) ?_
  filter_upwards [show Tᶜ ∈ ae volume by rw [mem_ae_iff, compl_compl]; exact hz] with z hz'
  exact potential_eq_of_germ ht hc hμ hν he z hz'

theorem measure_eq_of_exterior (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ht : IsCompact T) (hc : IsPreconnected Tᶜ)
    (hz : volume T = 0) (hμ : μ.support ⊆ T) (hν : ν.support ⊆ T)
    (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) : μ = ν :=
  measure_eq_of_germ ht hc hz hμ hν (cauchy_exterior_eq hk hQ hm
    (ht.of_isClosed_subset μ.isClosed_support hμ) (ht.of_isClosed_subset ν.isClosed_support hν)
    eμ eν)

/-- The implication needed from the geometry of the *full* locus. -/
theorem unique_on_auxiliary_locus (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    (ht : IsCompact (auxiliaryLocus k Q)) (hc : IsPreconnected (auxiliaryLocus k Q)ᶜ)
    (hz : volume (auxiliaryLocus k Q) = 0)
    (hμ : admissible k Q μ) (hν : admissible k Q ν)
    (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) : μ = ν := by
  obtain ⟨hfm, _, hsm⟩ := admissible_iff.mp hμ
  obtain ⟨hfn, _, hsn⟩ := admissible_iff.mp hν
  exact measure_eq_of_exterior hk hQ hm ht hc hz hsm hsn eμ eν

theorem unique_on_segment [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℂ} (hμ : μ.support ⊆ segment ℝ a b) (hν : ν.support ⊆ segment ℝ a b)
    (he : ∀ᶠ (z : ℂ) in cobounded ℂ, (∫ x, 1 / (z - x) ∂μ) = ∫ x, 1 / (z - x) ∂ν) :
    μ = ν := by
  obtain ⟨ht, hc, hz⟩ := segment_geometry a b
  exact measure_eq_of_germ ht hc hz hμ hν he

theorem unique_exterior_on_segment (hk : 2 ≤ k) (hQ : Q.natDegree = k + 1) (hm : Q.Monic)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℂ} (hμ : μ.support ⊆ segment ℝ a b) (hν : ν.support ⊆ segment ℝ a b)
    (eμ : solvesExterior k Q μ) (eν : solvesExterior k Q ν) : μ = ν := by
  obtain ⟨ht, hc, hz⟩ := segment_geometry a b
  exact measure_eq_of_exterior hk hQ hm ht hc hz hμ hν eμ eν

end HeunSpectralTrees.Periods
