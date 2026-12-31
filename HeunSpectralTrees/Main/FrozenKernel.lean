module

public import HeunSpectralTrees.Main.FrozenContinuity
public import HeunSpectralTrees.Main.Selection
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurable families of frozen Toeplitz limits -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open MeasureTheory ProbabilityTheory Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal

variable {k : ℕ} (A : Operator k)

theorem measurable_eval_open {G : Set ℂ} (h : IsOpen G) :
    @Measurable (ProbabilityMeasure ℂ) ℝ≥0∞ (borel _) _ (fun ν => (ν : Measure ℂ) G) := by
  let _ : MeasurableSpace (ProbabilityMeasure ℂ) := borel _
  have : BorelSpace (ProbabilityMeasure ℂ) := ⟨rfl⟩
  have hc : LowerSemicontinuous (fun ν : ProbabilityMeasure ℂ => (ν : Measure ℂ) G) := by
    rw [lowerSemicontinuous_iff_le_liminf]
    intro ν
    exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (tendsto_id (α := ProbabilityMeasure ℂ) (x := 𝓝 ν)) h
  exact hc.measurable

theorem measurable_probability_to_measure :
    @Measurable (ProbabilityMeasure ℂ) (Measure ℂ) (borel _) _
      (fun ν => (ν : Measure ℂ)) := by
  let _ : MeasurableSpace (ProbabilityMeasure ℂ) := borel _
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure BorelSpace.measurable_eq
    isPiSystem_isOpen
  exact fun _ h => measurable_eval_open h

theorem frozen_selection :
    ∃ μ : ℝ → ProbabilityMeasure ℂ, Measurable (fun x => (μ x : Measure ℂ)) ∧
      ∀ x : ℝ, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto (A.frozenMeasure x ∘ φ) atTop (𝓝 (μ x)) := by
  let _ : MetricSpace (ProbabilityMeasure ℂ) := metrizableSpaceMetric _
  let _ : MeasurableSpace (ProbabilityMeasure ℂ) := borel _
  have : BorelSpace (ProbabilityMeasure ℂ) := ⟨rfl⟩
  have hc (x : ℝ) : ∃ K : Set (ProbabilityMeasure ℂ), IsCompact K ∧
      ∀ n, A.frozenMeasure x n ∈ K :=
    ⟨_,Selection.compact_probabilities_on (isCompact_closedBall (0:ℂ) (A.rowBound x)),
      fun n => A.frozen_support x le_rfl n⟩
  obtain ⟨μ,hm,hμ⟩ := Subsequence.measurable_cluster
    (fun n (x : ℝ) => A.frozenMeasure x n) A.continuous_frozen_measure hc
  exact ⟨μ,measurable_probability_to_measure.comp hm,hμ⟩

theorem exists_frozen_kernel :
    ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ, FrozenLimits A κ := by
  obtain ⟨μ,hm,hμ⟩ := A.frozen_selection
  let κ : Kernel ℝ ℂ := ⟨fun x => (μ x : Measure ℂ),hm⟩
  have hi : IsMarkovKernel κ := ⟨fun x => (μ x).property⟩
  refine ⟨κ,hi,Eventually.of_forall fun x => ?_⟩
  obtain ⟨φ,hφ,ht⟩ := hμ x
  exact ⟨φ,hφ,ht⟩

/-- A frozen average with the prescribed exterior potential exists without
requiring pointwise convergence of the entire frozen sequence. -/
theorem exists_comparison_average {μ : ProbabilityMeasure ℂ}
    (hk : 1 < k) (hμ : Tendsto A.spectralMeasure atTop (𝓝 μ)) :
    ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ, FrozenLimits A κ ∧
      IsCompact (κ ∘ₘ mixingMeasure).support ∧
      ∀ z : ℂ, ¬ IsBounded (connectedComponentIn
        ((μ : Measure ℂ).support ∪ (κ ∘ₘ mixingMeasure).support)ᶜ z) →
        Selection.logKernel μ z = Selection.logKernel (κ ∘ₘ mixingMeasure) z := by
  obtain ⟨κ,hκ,h⟩ := A.exists_frozen_kernel
  exact ⟨κ,hκ,h,h.compact,fun _ hz => frozen_exterior hk hμ h hz⟩

end HeunSpectralTrees.Operator
