module

public import HeunSpectralTrees.Selection.Localization
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Simultaneous extraction of zero-counting probabilities
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric
open scoped NNReal

namespace HeunSpectralTrees.Selection

theorem compact_probabilities_on {K : Set ℂ} (hK : IsCompact K) :
    IsCompact {σ : ProbabilityMeasure ℂ | (σ : Measure ℂ) Kᶜ = 0} := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ ↦ K) (u := fun _ ↦ (0 : ℝ≥0)) tendsto_const_nhds
    (fun _ ↦ hK) (Or.inr monotone_const)
  simpa only [nonpos_iff_eq_zero, forall_const, ProbabilityMeasure.null_iff_toMeasure_null] using h

theorem joint_subsequence_on {K : Set ℂ} (hK : IsCompact K)
    {μs : ℕ → ℕ → ProbabilityMeasure ℂ}
    (h : ∀ᶠ i in atTop, ∀ j, (μs i j : Measure ℂ) Kᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ProbabilityMeasure ℂ), StrictMono φ ∧
      ∀ j, Tendsto (fun i ↦ μs (φ i) j) atTop (𝓝 (σ j)) := by
  let L := {σ : ProbabilityMeasure ℂ | (σ : Measure ℂ) Kᶜ = 0}
  have hL : IsCompact (Set.univ.pi (fun _ : ℕ ↦ L)) :=
    isCompact_univ_pi (fun _ ↦ compact_probabilities_on hK)
  have h' : ∀ᶠ i in atTop, μs i ∈ Set.univ.pi (fun _ : ℕ ↦ L) :=
    h.mono fun _ hi j _ ↦ hi j
  obtain ⟨σ,_,φ,hφ,hσ⟩ := hL.tendsto_subseq' h'.frequently
  exact ⟨φ,σ,hφ,tendsto_pi_nhds.mp hσ⟩

theorem joint_jet_subsequence {k : ℕ} {A : ℕ → Operator k} {B : Operator k}
    {S : ℕ → ℂ[X]} {b t : ℕ → ℂ}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (he : ∀ᶠ i in atTop, (A i).differential (S i) = b i • ((X - C (t i)) * S i))
    (ha : ∀ l ∈ Finset.Icc 1 k, ∀ m ≤ l+1,
      Tendsto (fun i ↦ ((A i).Q l).coeff m) atTop (𝓝 ((B.Q l).coeff m))) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ProbabilityMeasure ℂ), StrictMono φ ∧
      ∀ j ≤ k, Tendsto (fun i ↦ zeroMeasure (jet (S (φ i)) j)) atTop (𝓝 (σ j)) ∧
        (σ j : Measure ℂ).support ⊆ convexHull ℝ ((B.Q k).rootSet ℂ) := by
  obtain ⟨R,hR⟩ := roots_eventually_bounded hd he ha
  let μs (i j : ℕ) := zeroMeasure (jet (S i) (min j k))
  have h : ∀ᶠ i in atTop, ∀ j, (μs i j : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
    filter_upwards [hR, hd.eventually (eventually_gt_atTop k)] with i hi hi'
    intro j
    have hj : min j k < (S i).natDegree := (min_le_right _ _).trans_lt hi'
    refine zeroMeasure_compl_eq_zero (by rw [natDegree_jet]; omega) ?_
    exact (jet_roots_subset _ hj.le).trans (convexHull_min hi (convex_closedBall _ _))
  obtain ⟨φ,σ,hφ,hσ⟩ := joint_subsequence_on (isCompact_closedBall (0 : ℂ) R) h
  refine ⟨φ,σ,hφ,fun j hj ↦ ?_⟩
  have hw : Tendsto (fun i ↦ zeroMeasure (jet (S (φ i)) j)) atTop (𝓝 (σ j)) := by
    simpa only [μs, min_eq_left hj] using hσ j
  have ht := hφ.tendsto_atTop
  exact ⟨hw, support_zeroMeasure_limit (A := A ∘ φ) (B := B) (S := S ∘ φ) (b := b ∘ φ)
    (t := t ∘ φ) (hd.comp ht) (ht.eventually he)
    (fun l hl m hm ↦ (ha l hl m hm).comp ht) hw⟩

end HeunSpectralTrees.Selection
