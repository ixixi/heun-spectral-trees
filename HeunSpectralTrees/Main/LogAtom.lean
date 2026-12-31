module

public import HeunSpectralTrees.Selection.ChartWeakGradient
public import HeunSpectralTrees.Selection.ChartDistribution
public import HeunSpectralTrees.Selection.RegularPotential
public import Mathlib.Data.EReal.Basic

/-! # Pointwise logarithmic potentials and their distributional representative -/

@[expose] public noncomputable section
namespace HeunSpectralTrees
open MeasureTheory Selection Set Filter
open scoped Topology

/-- On compact supports the positive part of the logarithm is bounded. An
atom on the diagonal or a nonintegrable negative part gives minus infinity. -/
def potential (μ : Measure ℂ) (z : ℂ) : EReal := by
  classical
  exact if μ {z} = 0 ∧ Integrable (fun x ↦ Real.log ‖z-x‖) μ then
    (logKernel μ z : EReal) else ⊥

theorem potential_at_atom {μ : Measure ℂ} {z : ℂ} (h : μ {z} ≠ 0) :
    potential μ z = ⊥ := by
  simp [potential,h]

theorem potential_of_integrable {μ : Measure ℂ} {z : ℂ} (h : μ {z} = 0)
    (hi : Integrable (fun x ↦ Real.log ‖z-x‖) μ) :
    potential μ z = (logKernel μ z : EReal) := by
  simp [potential,h,hi]

variable {μ : ProbabilityMeasure ℂ}

theorem log_integrable_ae (hs : IsCompact (μ : Measure ℂ).support) :
    ∀ᵐ z ∂volume, Integrable (fun x ↦ Real.log ‖z-x‖) (μ : Measure ℂ) := by
  have h := chart_translated_integrable (w := id) measurable_id hs
    (fun _ _ ↦ analyticAt_id) (Set.injOn_id _) (fun _ _ ↦ by simp)
    hs (by fun_prop) locallyIntegrable_logKernel
  filter_upwards [(ae_restrict_iff' hs.measurableSet).mp h.prod_right_ae] with z hz
  by_cases h' : z ∈ (μ : Measure ℂ).support
  · exact hz h'
  · exact integrable_log_off_support hs h'

theorem potential_ae (hs : IsCompact (μ : Measure ℂ).support) :
    ∀ᵐ z ∂volume, potential μ z = (logKernel μ z : EReal) := by
  have he : ∀ᵐ z : ℂ ∂volume, ∀ᵐ w ∂(μ : Measure ℂ), z ≠ w :=
    (Measure.ae_ae_comm (p := fun z w : ℂ ↦ z ≠ w)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (.of_forall fun w ↦ by simp [ae_iff])
  filter_upwards [log_integrable_ae hs,he] with z hz hn
  exact potential_of_integrable (measure_eq_zero_iff_ae_notMem.mpr
    (hn.mono fun w h ↦ h.symm)) hz

theorem potential_gradient (hs : IsCompact (μ : Measure ℂ).support) :
    ChartDerivative (logKernel μ) (cauchy μ) univ := by
  have h := chartDerivative_pulledField (w := id) (U := univ) measurable_id
    (fun _ _ ↦ analyticAt_id) (Set.injOn_id _) (fun _ _ ↦ by simp) hs
  rw [show pulledField μ id = cauchy μ by ext z; simp [pulledField]] at h
  exact h

end HeunSpectralTrees
