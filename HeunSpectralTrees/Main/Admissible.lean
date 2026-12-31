module

public import HeunSpectralTrees.Band.Enclosure
public import HeunSpectralTrees.Selection.Test
public import HeunSpectralTrees.Selection.Hausdorff
public import HeunSpectralTrees.Periods.Support

/-! # The support test for actual spectral limit measures -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Metric Filter Topology

variable {k : ℕ} {A : ℕ → Operator k} {B : Operator k} {N : ℕ → ℕ}
  {μ : ProbabilityMeasure ℂ}

theorem spectral_hit_sequence
    (hw : Tendsto (fun i => (A i).spectralMeasure (N i)) atTop (𝓝 μ))
    {t : ℂ} (ht : t ∈ (μ : Measure ℂ).support) :
    ∃ (φ : ℕ → ℕ) (z : ℕ → ℂ), Tendsto φ atTop atTop ∧
      (∀ i, ((A (φ i)).matrix (N (φ i))).charpoly.IsRoot (z i)) ∧
      Tendsto z atTop (𝓝 t) := by
  have h (i : ℕ) : ∃ n ≥ i, ∃ z ∈ (A n).spectralRoots (N n),
      dist z t < 1 / ((i : ℝ)+1) := by
    obtain ⟨n,hn,z,hz,hd⟩ := ((eventually_ge_atTop i).and
      (Selection.eventually_hit_support hw ht
        (by positivity : 0 < 1 / ((i : ℝ)+1)))).exists
    rw [Selection.support_spectralMeasure] at hz
    exact ⟨n,hn,z,Multiset.mem_toFinset.mp hz,(dist_comm _ _).trans_lt hd⟩
  choose φ hφ z hz hd using h
  refine ⟨φ,z,tendsto_atTop_mono hφ tendsto_id,
    fun i => isRoot_of_mem_roots (hz i), ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with i hi
  exact (hd i).trans hi

/-- The support of every weak limit passes the pointwise admissibility
test, even along a convergent sequence of operators with varying lower terms. -/
theorem CoefficientsTendsto.admissible_limit (hA : CoefficientsTendsto A B)
    (hk : 1 < k) (hN : Tendsto N atTop atTop)
    (hw : Tendsto (fun i => (A i).spectralMeasure (N i)) atTop (𝓝 μ)) :
    Periods.admissible k (B.Q k) μ ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) := by
  have h (t : ℂ) (ht : t ∈ (μ : Measure ℂ).support) :
      t ∈ convexHull ℝ ((B.Q k).rootSet ℂ) ∧
        Periods.admitsAuxiliary k (B.Q k) t := by
    obtain ⟨φ,z,hφ,hz,hlim⟩ := spectral_hit_sequence hw ht
    have hsub : CoefficientsTendsto (A ∘ φ) B :=
      fun j hj l hl => (hA j hj l hl).comp hφ
    obtain ⟨σ,hs,hpow⟩ := Selection.auxiliary_of_spectral_sequence (hN.comp hφ)
      hsub (Eventually.of_forall hz) hlim
    have hc := ((B.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ
    constructor
    · by_cases ht' : (B.Q k).eval t = 0
      · apply subset_convexHull ℝ _
        rw [mem_rootSet, coe_aeval_eq_eval]
        exact ⟨B.monic.ne_zero,ht'⟩
      exact hs (Selection.moving_zero_mem_support hk ht' hpow)
    · exact (Periods.auxiliary_iff_cleared B.monic.ne_zero k t).mpr
        ⟨σ,hc.of_isClosed_subset Measure.isClosed_support hs,hpow⟩
  have hs : (μ : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) :=
    fun t ht => (h t ht).1
  exact ⟨⟨inferInstance,(((B.Q k).rootSet_finite ℂ).isCompact_convexHull ℝ).of_isClosed_subset
    Measure.isClosed_support hs,fun t ht _ => (h t ht).2⟩,hs⟩

theorem CoefficientsTendsto.spectral_concentration (hA : CoefficientsTendsto A B)
    (hN : Tendsto N atTop atTop) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop,
      ((A i).spectralMeasure (N i) : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
  obtain ⟨R,hR,hb⟩ := hA.spectra_bounded hN
  refine ⟨R,hR,?_⟩
  filter_upwards [hb] with i hi
  refine measure_mono_null (Set.compl_subset_compl.mpr ?_) Measure.measure_compl_support
  rw [Selection.support_spectralMeasure]
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact hi x (Multiset.mem_toFinset.mp hx)

theorem CoefficientsTendsto.admissible_subsequence (hA : CoefficientsTendsto A B)
    (hk : 1 < k) (hN : Tendsto N atTop atTop) :
    ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℂ), StrictMono φ ∧
      Tendsto (fun i => (A (φ i)).spectralMeasure (N (φ i))) atTop (𝓝 ν) ∧
      Periods.admissible k (B.Q k) ν ∧
      (ν : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) := by
  obtain ⟨R,_,hb⟩ := hA.spectral_concentration hN
  have hc := Selection.compact_probabilities_on (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨ν,_,φ,hφ,hν⟩ := hc.tendsto_subseq'
    (x := fun i => (A i).spectralMeasure (N i)) hb.frequently
  have hs := hφ.tendsto_atTop
  have hsub : CoefficientsTendsto (A ∘ φ) B := fun j hj l hl => (hA j hj l hl).comp hs
  exact ⟨φ,ν,hφ,hν,hsub.admissible_limit hk (hN.comp hs) hν⟩

end HeunSpectralTrees.Operator
