module

public import HeunSpectralTrees.Selection.Parameters
public import HeunSpectralTrees.Selection.Test

/-!
# Local exclusion in the joint coefficient space
-/

@[expose] public noncomputable section

open Filter Topology Metric MeasureTheory

namespace HeunSpectralTrees.Selection

variable {k : ℕ} (A : Operator k) {x : JointPoint k}

/-- Failure of local exclusion gives an actual probability solving the
auxiliary Cauchy equation for the central parameter. -/
theorem joint_exclusion (hk : 1 < k) (hx : (monicPolynomial x.1).eval x.2 ≠ 0)
    (hsep : ¬ ∃ σ : ProbabilityMeasure ℂ, IsCompact (σ : Measure ℂ).support ∧
      ∀ᵐ z ∂volume, cauchy σ z ^ k = (z-x.2)/(monicPolynomial x.1).eval z) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ ball x r,
      ((withLeading y.1 A).matrix n).charpoly.eval y.2 ≠ 0 := by
  by_contra h
  have hn (i : ℕ) : ∃ n ≥ i, ∃ y ∈ ball x (1/((i : ℝ)+1)),
      ((withLeading y.1 A).matrix n).charpoly.eval y.2 = 0 := by
    by_contra! hn
    exact h ⟨_,by positivity,(eventually_ge_atTop i).mono hn⟩
  choose N hN y hy he using hn
  have ht : Tendsto y atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with i hi
    exact (mem_ball.mp (hy i)).trans hi
  obtain ⟨σ,hσ,_,_,hC⟩ := spectral_test (A := fun i ↦ withLeading (y i).1 A)
    (B := withLeading x.1 A) (N := N) (t := fun i ↦ (y i).2) hk
    (tendsto_atTop_mono hN tendsto_id)
    (fun j _ l _ ↦ ((continuous_leading_coeff A j l).tendsto x).comp ht)
    (Eventually.of_forall he) ((continuous_snd.tendsto x).comp ht) (by rw [withLeading_top]; exact hx)
  rw [withLeading_top] at hC
  exact hsep ⟨σ,hσ,hC⟩

end HeunSpectralTrees.Selection
