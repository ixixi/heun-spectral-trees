module

public import HeunSpectralTrees.Main.FrozenLaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Exterior equality for averages of frozen Toeplitz limits -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology MeasureTheory Metric Polynomial ProbabilityTheory Bornology
open scoped ENNReal MeasureTheory

variable {k : ℕ} {A : Operator k} {κ : Kernel ℝ ℂ} [IsMarkovKernel κ]

def mixingMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance mixing_probability : IsProbabilityMeasure mixingMeasure := by
  rw [isProbabilityMeasure_iff, mixingMeasure, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc]
  simp

/-- This allows arbitrary measurable choices of subsequential limits. -/
def FrozenLimits (A : Operator k) (κ : Kernel ℝ ℂ) [IsMarkovKernel κ] : Prop :=
  ∀ᵐ (x : ℝ) ∂mixingMeasure, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    Tendsto (A.frozenMeasure x ∘ φ) atTop (𝓝 (⟨κ x, inferInstance⟩ : ProbabilityMeasure ℂ))

theorem FrozenLimits.concentration (h : FrozenLimits A κ) :
    ∃ R : ℝ, 0 < R ∧ (κ ∘ₘ mixingMeasure) (closedBall 0 R)ᶜ = 0 := by
  obtain ⟨R,hR,hr⟩ := A.rowBound_uniform
  refine ⟨R,hR,?_⟩
  have hx : ∀ᵐ x ∂mixingMeasure, x ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  change ∀ᵐ x ∂(κ ∘ₘ mixingMeasure), x ∈ closedBall (0:ℂ) R
  apply Measure.ae_comp_of_ae_ae isClosed_closedBall.measurableSet
  filter_upwards [h,hx] with x hl hm
  obtain ⟨φ,_,hφ⟩ := hl
  exact Selection.concentration_of_convergence hφ (Eventually.of_forall
    fun i => A.frozen_support x (hr x ⟨hm.1.le,hm.2⟩) (φ i))

theorem FrozenLimits.compact (h : FrozenLimits A κ) :
    IsCompact (κ ∘ₘ mixingMeasure).support := by
  obtain ⟨R,_,hr⟩ := h.concentration
  exact (isCompact_closedBall (0:ℂ) R).of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_closedBall hr)

theorem FrozenLimits.moments (h : FrozenLimits A κ) (m : ℕ) :
    (∫ z, z^m ∂(κ ∘ₘ mixingMeasure)) = A.moment m := by
  have hc : Continuous (fun z : ℂ => z^m) := continuous_id.pow m
  have hi := hc.continuousOn.integrableOn_compact (μ := κ ∘ₘ mixingMeasure) h.compact
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem
    (s := (κ ∘ₘ mixingMeasure).support) Measure.support_mem_ae] at hi
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi, Kernel.const_apply, moment,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  obtain ⟨φ,hφ,hν⟩ := hx
  exact A.frozen_limit_moment x hφ hν m

/-- No geometric comparison between the two supports is assumed. -/
theorem frozen_exterior {μ : ProbabilityMeasure ℂ}
    (hk : 1 < k) (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ)) (hκ : FrozenLimits A κ)
    {z : ℂ} (hz : ¬ IsBounded (connectedComponentIn
      ((μ : Measure ℂ).support ∪ (κ ∘ₘ mixingMeasure).support)ᶜ z)) :
    Selection.logKernel μ z = Selection.logKernel (κ ∘ₘ mixingMeasure) z := by
  have ha : CoefficientsTendsto (fun _ => A) A := fun _ _ _ _ => tendsto_const_nhds
  have hc := (ha.admissible_limit hk tendsto_id hμ).1.2.1
  exact exterior_potential_eq_of_moments hc hκ.compact
    (fun m => (ha.limit_moments tendsto_id hμ m).trans (hκ.moments m).symm) hz

end HeunSpectralTrees.Operator
