module

public import HeunSpectralTrees.Selection.Counting
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences

/-!
# Hausdorff convergence on the spectral side

The lower inclusion is measure theoretic. The upper inclusion requires
localization and exclusion of accumulation points outside the proposed set.
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric
open scoped ENNReal Classical

namespace HeunSpectralTrees.Selection

theorem support_spectralMeasure {k : ℕ} (A : Operator k) (n : ℕ) :
    (A.spectralMeasure n : Measure ℂ).support = (A.spectralRoots n).toFinset := by
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed (Finset.finite_toSet _).isClosed
    change (((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.spectralRoots n))
      ((A.spectralRoots n).toFinset : Set ℂ)ᶜ = 0
    have hzero (s : Multiset ℂ) (K : Set ℂ) (hs : ∀ z ∈ s, z ∈ K) :
        pointMasses s Kᶜ = 0 := by
      induction s using Multiset.induction_on with
      | empty => simp [pointMasses]
      | cons z s ih =>
        have hz := hs z (Multiset.mem_cons_self z s)
        have hh := ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
        simp [pointMasses_cons, hh, Measure.dirac_apply, Set.indicator, hz]
    rw [Measure.smul_apply, hzero _ _ (fun _ hx ↦ Multiset.mem_toFinset.mpr hx), smul_zero]
  · intro x hx
    have hmem := Multiset.mem_toFinset.mp hx
    refine (Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
    rw [A.spectralMeasure_singleton]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr (by finiteness), Nat.cast_pos.mpr
      (Multiset.count_pos.mpr hmem)⟩

variable {μ : ProbabilityMeasure ℂ} {μs : ℕ → ProbabilityMeasure ℂ}
    {K T : Set ℂ} {F : ℕ → Set ℂ}

theorem eventually_hit_support (hw : Tendsto μs atTop (𝓝 μ))
    {x : ℂ} (hx : x ∈ (μ : Measure ℂ).support) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∃ y ∈ (μs i : Measure ℂ).support, dist x y < r := by
  have h := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr)
  have hp := h.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_ball)
  filter_upwards [eventually_lt_of_lt_liminf hp] with i hi
  obtain ⟨y,hy,hy'⟩ := Measure.nonempty_inter_support_of_pos hi
  exact ⟨y,hy',by rw [dist_comm]; exact mem_ball.mp hy⟩

theorem lower_inclusion (hw : Tendsto μs atTop (𝓝 μ))
    (hc : IsCompact (μ : Measure ℂ).support) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ x ∈ (μ : Measure ℂ).support,
      ∃ y ∈ (μs i : Measure ℂ).support, dist x y ≤ r := by
  by_contra h
  have hh : ∃ᶠ i in atTop, ∃ x ∈ (μ : Measure ℂ).support,
      ∀ y ∈ (μs i : Measure ℂ).support, r < dist x y := by
    refine (not_eventually.mp h).mono fun i hi ↦ ?_
    push Not at hi
    exact hi
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hh
  choose x hx hx' using hbad
  obtain ⟨a,ha,ψ,hψ,ht⟩ := hc.tendsto_subseq hx
  have hy := (hφ.comp hψ).tendsto_atTop.eventually (eventually_hit_support hw ha (half_pos hr))
  obtain ⟨n,⟨y,hy',hy''⟩,hn⟩ := (hy.and (ht.eventually (ball_mem_nhds a (half_pos hr)))).exists
  have hd : dist (x (ψ n)) a < r/2 := mem_ball.mp hn
  have hd' := (dist_triangle (x (ψ n)) a y).trans_lt (add_lt_add hd hy'')
  rw [add_halves] at hd'
  exact (hx' (ψ n) y hy').not_ge hd'.le

theorem upper_inclusion (hc : IsCompact K) (hb : ∀ᶠ i in atTop, F i ⊆ K)
    (hex : ∀ (φ : ℕ → ℕ) (z : ℕ → ℂ) (w : ℂ), StrictMono φ →
      (∀ i, z i ∈ F (φ i)) → Tendsto z atTop (𝓝 w) → w ∈ T)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ x ∈ F i, ∃ y ∈ T, dist x y ≤ r := by
  by_contra h
  have hh : ∃ᶠ i in atTop, ∃ x ∈ F i, ∀ y ∈ T, r < dist x y := by
    refine (not_eventually.mp h).mono fun i hi ↦ ?_
    push Not at hi
    exact hi
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hh
  choose x hx hx' using hbad
  have hK : ∀ᶠ n in atTop, x n ∈ K :=
    (hφ.tendsto_atTop.eventually hb).mono fun n hn ↦ hn (hx n)
  obtain ⟨a,_,ψ,hψ,ht⟩ := hc.tendsto_subseq' hK.frequently
  have ha := hex (φ ∘ ψ) (x ∘ ψ) a (hφ.comp hψ) (fun i ↦ hx (ψ i)) ht
  obtain ⟨n,hn⟩ := (ht.eventually (ball_mem_nhds a hr)).exists
  exact (hx' (ψ n) a ha).not_ge (mem_ball.mp hn).le

theorem tendsto_hausdorffDist_of_exclusion
    (hw : Tendsto μs atTop (𝓝 μ))
    (hc : IsCompact K)
    (hb : ∀ᶠ i in atTop, (μs i : Measure ℂ).support ⊆ K)
    (ht : (μ : Measure ℂ).support = T)
    (hex : ∀ (φ : ℕ → ℕ) (z : ℕ → ℂ) (w : ℂ), StrictMono φ →
      (∀ i, z i ∈ (μs (φ i) : Measure ℂ).support) → Tendsto z atTop (𝓝 w) → w ∈ T) :
    Tendsto (fun i ↦ hausdorffDist (μs i : Measure ℂ).support T) atTop (𝓝 0) := by
  have hm : (μ : Measure ℂ).support ⊆ K := by
    apply Measure.support_subset_of_isClosed hc.isClosed
    have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hc.isClosed.isOpen_compl
    have hz : (fun i ↦ (μs i : Measure ℂ) Kᶜ) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hb] with i hi
      exact measure_mono_null (Set.compl_subset_compl.mpr hi) Measure.measure_compl_support
    rw [liminf_congr hz, liminf_const] at hl
    exact nonpos_iff_eq_zero.mp hl
  have hcompact := hc.of_isClosed_subset Measure.isClosed_support hm
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hlo := lower_inclusion hw hcompact (half_pos hε)
  rw [ht] at hlo
  filter_upwards [hlo, upper_inclusion hc hb hex (half_pos hε)] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  exact (hausdorffDist_le_of_mem_dist (half_pos hε).le hi' hi).trans_lt (half_lt_self hε)

end HeunSpectralTrees.Selection
