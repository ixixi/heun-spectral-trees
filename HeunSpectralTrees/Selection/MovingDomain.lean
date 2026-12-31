module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.Complex.Basic

/-!
# Weak convergence on varying domains

Compact subsets of the interior and of the exterior stabilize. Open tail
intersections, and their closed complements, then suffice for both bounds.
No uniform support hypothesis is required for this implication.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace HeunSpectralTrees.Selection

variable {Ω : Set ℂ} {D : ℕ → Set ℂ}

/-- An open subset common to all the domains from index n on. -/
def commonInterior (D : ℕ → Set ℂ) (n : ℕ) : Set ℂ :=
  interior (⋂ i ≥ n, D i)

theorem commonInterior_mono (D : ℕ → Set ℂ) : Monotone (commonInterior D) := by
  intro m n h
  apply interior_mono
  exact iInter₂_mono' fun i hi ↦ ⟨i, h.trans hi, Subset.rfl⟩

theorem commonInterior_subset (D : ℕ → Set ℂ) {n i : ℕ} (hi : n ≤ i) :
    commonInterior D n ⊆ D i :=
  interior_subset.trans (iInter₂_subset i hi)

theorem interior_subset_commonInterior
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ interior Ω → ∀ᶠ i in atTop, K ⊆ D i) :
    interior Ω ⊆ ⋃ n, commonInterior D n := by
  intro z hz
  obtain ⟨r, hr, hrz⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h _ (isCompact_closedBall z r) hrz)
  exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds z hr) (subset_iInter₂ hn))⟩

variable {μ : ProbabilityMeasure ℂ} {μs : ℕ → ProbabilityMeasure ℂ}

theorem liminf_moving_domain (hw : Tendsto μs atTop (𝓝 μ))
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ interior Ω → ∀ᶠ i in atTop, K ⊆ D i) :
    (μ : Measure ℂ) (interior Ω) ≤ atTop.liminf fun i ↦ (μs i : Measure ℂ) (D i) := by
  refine (measure_mono (interior_subset_commonInterior h)).trans ?_
  rw [(commonInterior_mono D).measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have h₁ : IsOpen (commonInterior D n) := isOpen_interior
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw h₁).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  exact measure_mono (commonInterior_subset D hi)

theorem limsup_moving_domain (hw : Tendsto μs atTop (𝓝 μ))
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ interior Ωᶜ → ∀ᶠ i in atTop, K ⊆ (D i)ᶜ) :
    (atTop.limsup fun i ↦ (μs i : Measure ℂ) (D i)) ≤ (μ : Measure ℂ) (closure Ω) := by
  let G := commonInterior (fun i ↦ (D i)ᶜ)
  have hG : Monotone G := commonInterior_mono _
  have hU : (⋂ n, (G n)ᶜ) ⊆ closure Ω := by
    rw [← compl_iUnion, closure_eq_compl_interior_compl]
    exact compl_subset_compl.mpr (interior_subset_commonInterior h)
  refine le_trans ?_ (measure_mono hU)
  have hC (n : ℕ) : IsClosed (G n)ᶜ := isOpen_interior.isClosed_compl
  have hA : Antitone (fun n ↦ (G n)ᶜ) := fun _ _ hn ↦ compl_subset_compl.mpr (hG hn)
  rw [hA.measure_iInter (fun n ↦ (hC n).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n ↦ ?_
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (hC n))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  exact measure_mono (fun _ hx hy ↦ commonInterior_subset (fun i ↦ (D i)ᶜ) hi hy hx)

theorem tendsto_moving_domain (hw : Tendsto μs atTop (𝓝 μ))
    (hΩ : (μ : Measure ℂ) (frontier Ω) = 0)
    (h : ∀ K : Set ℂ, IsCompact K → Disjoint K (frontier Ω) →
      ∀ᶠ i in atTop, ∀ z ∈ K, z ∈ D i ↔ z ∈ Ω) :
    Tendsto (fun i ↦ (μs i : Measure ℂ) (D i)) atTop (𝓝 ((μ : Measure ℂ) Ω)) := by
  apply tendsto_of_le_liminf_of_limsup_le
  · rw [← measure_interior_of_null_frontier hΩ]
    refine liminf_moving_domain hw ?_
    intro K hK hsub
    have hd : Disjoint K (frontier Ω) :=
      Set.disjoint_left.mpr fun _ hk hf ↦ hf.2 (hsub hk)
    filter_upwards [h K hK hd] with i hi
    exact fun z hz ↦ (hi z hz).mpr (interior_subset (hsub hz))
  · rw [← measure_closure_of_null_frontier hΩ]
    refine limsup_moving_domain hw ?_
    intro K hK hsub
    have hd : Disjoint K (frontier Ω) := by
      rw [← frontier_compl]
      exact Set.disjoint_left.mpr fun _ hk hf ↦ hf.2 (hsub hk)
    filter_upwards [h K hK hd] with i hi
    exact fun z hz hx ↦ interior_subset (hsub hz) ((hi z hz).mp hx)
  · infer_param
  · infer_param

end HeunSpectralTrees.Selection
