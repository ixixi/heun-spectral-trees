module

public import HeunSpectralTrees.Main.FirstOrder
public import HeunSpectralTrees.Periods.Line

/-! # The uniform law on a segment, including its point degeneration -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial Filter Topology MeasureTheory Metric

variable (a b : ℂ)

theorem segmentPoint_continuous : Continuous (segmentPoint a b) := by
  unfold segmentPoint
  fun_prop

theorem segmentPoint_image :
    segmentPoint a b '' Set.Icc (0:ℝ) 1 = segment ℝ a b := by
  rw [segment_eq_image']
  simp only [Complex.real_smul]
  rfl

def uniformSegment : ProbabilityMeasure ℂ :=
  ⟨Measure.map (segmentPoint a b) mixingMeasure, by
    rw [isProbabilityMeasure_iff, Measure.map_apply (segmentPoint_continuous a b).measurable
      MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩

theorem mixing_support :
    mixingMeasure.support = Set.Icc (0:ℝ) 1 := by
  have he : closure (Set.Ioo (0:ℝ) 1) = Set.Icc (0:ℝ) 1 := closure_Ioo zero_ne_one
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => ⟨hx.1.le,hx.2⟩
  rw [← he]
  apply closure_minimal _ Measure.isClosed_support
  intro x hx
  apply Measure.interior_inter_support
  exact ⟨mem_interior_iff_mem_nhds.mpr (Ioc_mem_nhds hx.1 hx.2),
    by rw [Measure.support_eq_univ]; exact Set.mem_univ _⟩

theorem uniformSegment_support :
    (uniformSegment a b : Measure ℂ).support = segment ℝ a b := by
  let f := segmentPoint a b
  have hf := segmentPoint_continuous a b
  have hT := (Periods.segment_geometry a b).1.isClosed
  change (Measure.map f mixingMeasure).support = _
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hT
    rw [mem_ae_map_iff hf.aemeasurable hT.measurableSet]
    filter_upwards [Measure.support_mem_ae (μ := mixingMeasure)] with x hx
    rw [mixing_support] at hx
    rw [Set.mem_preimage,← segmentPoint_image]
    exact Set.mem_image_of_mem _ hx
  have h : f ⁻¹' (Measure.map f mixingMeasure).support ∈ ae mixingMeasure :=
    (mem_ae_map_iff hf.aemeasurable Measure.isClosed_support.measurableSet).mp
      Measure.support_mem_ae
  rw [← segmentPoint_image,← mixing_support]
  exact Set.image_subset_iff.mpr (Measure.support_subset_of_isClosed
    (Measure.isClosed_support.preimage hf) h)

variable {a b} (A : Operator 1)

theorem first_order_weak (h : A.Q 1 = (X - C a) * (X - C b)) :
    Tendsto A.spectralMeasure atTop (𝓝 (uniformSegment a b)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  change Tendsto _ _ (𝓝 (∫ z, f z ∂(Measure.map (segmentPoint a b) mixingMeasure)))
  rw [integral_map (segmentPoint_continuous a b).aemeasurable
    f.continuous.aestronglyMeasurable]
  simpa only [intervalIntegral.integral_of_le zero_le_one, mixingMeasure] using
    A.integral_limit_one h f.continuous

theorem first_order_hausdorff (h : A.Q 1 = (X - C a) * (X - C b)) :
    Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ) (segment ℝ a b))
      atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, (A.spectralMeasure n : Measure ℂ).support ⊆ segment ℝ a b := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [Selection.support_spectralMeasure,A.spectralRoots_one h hn]
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    rw [← segmentPoint_image]
    refine ⟨i.val/(n:ℝ),⟨by positivity,?_⟩,rfl⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hc := (Periods.segment_geometry a b).1
  have hh := Selection.tendsto_hausdorffDist_of_exclusion (A.first_order_weak h) hc hb
    (uniformSegment_support a b) (fun φ z w hφ hz ht => hc.isClosed.mem_of_tendsto ht
      ((hφ.tendsto_atTop.eventually hb).mono fun i hi => hi (hz i)))
  simpa only [Selection.support_spectralMeasure] using hh

theorem first_order :
    ∃ a b : ℂ, A.Q 1 = (X - C a) * (X - C b) ∧
      Tendsto A.spectralMeasure atTop (𝓝 (uniformSegment a b)) ∧
      (uniformSegment a b : Measure ℂ).support = segment ℝ a b ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (segment ℝ a b)) atTop (𝓝 0) := by
  have hd : (A.Q 1).roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, A.degree_top]
  obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp hd
  have h := (IsAlgClosed.splits (A.Q 1)).eq_prod_roots_of_monic A.monic
  have he : A.Q 1 = (X - C a) * (X - C b) := by simpa [hab] using h
  exact ⟨a,b,he,A.first_order_weak he, uniformSegment_support a b,A.first_order_hausdorff he⟩

end HeunSpectralTrees.Operator
