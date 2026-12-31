module

public import HeunSpectralTrees.Selection.KernelConvergence
public import HeunSpectralTrees.Selection.KernelBounds
public import HeunSpectralTrees.Selection.Diagonal
public import HeunSpectralTrees.Selection.Compactness

/-!
# One subsequence for both kernels and every relevant derivative order
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {R : ℝ} {μs : ℕ → ℕ → ProbabilityMeasure ℂ}
    {σ : ℕ → ProbabilityMeasure ℂ}

theorem ae_kernel_subsequence
    (hw : ∀ j ≤ k, Tendsto (fun i ↦ μs i j) atTop (𝓝 (σ j)))
    (hm : ∀ j ≤ k, (σ j : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hms : ∀ j ≤ k, ∀ᶠ i in atTop, (μs i j : Measure ℂ) (closedBall 0 R)ᶜ = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ z ∂volume, ∀ j < k,
        Tendsto (fun i ↦ cauchy (μs (φ i) j) z) atTop (𝓝 (cauchy (σ j) z))) ∧
      ∀ᵐ z ∂volume, ∀ j ≤ k,
        Tendsto (fun i ↦ logKernel (μs (φ i) j) z) atTop (𝓝 (logKernel (σ j) z)) := by
  have hc (j : Fin (k+1)) (n : ℕ) :
      TendstoInMeasure (volume.restrict (closedBall (0 : ℂ) n))
        (fun i ↦ cauchy (μs i j)) atTop (cauchy (σ j)) :=
    tendstoInMeasure_average_local (hw j (Nat.le_of_lt_succ j.isLt))
      (by fun_prop) locallyIntegrable_cauchyKernel (hm j (Nat.le_of_lt_succ j.isLt))
      (hms j (Nat.le_of_lt_succ j.isLt)) n
  obtain ⟨φ,hφ,hc'⟩ := joint_ae_subsequence hc
  have hu (j : Fin (k+1)) (n : ℕ) :
      TendstoInMeasure (volume.restrict (closedBall (0 : ℂ) n))
        (fun i ↦ logKernel (μs (φ i) j)) atTop (logKernel (σ j)) := by
    have hj := Nat.le_of_lt_succ j.isLt
    exact tendstoInMeasure_average_local ((hw j hj).comp hφ.tendsto_atTop)
      (by fun_prop) locallyIntegrable_logKernel (hm j hj)
      (hφ.tendsto_atTop.eventually (hms j hj)) n
  obtain ⟨ψ,hψ,hu'⟩ := joint_ae_subsequence hu
  exact ⟨φ ∘ ψ,hφ.comp hψ,
    hc'.mono fun _ hz j hj ↦ (hz ⟨j,by omega⟩).comp hψ.tendsto_atTop,
    hu'.mono fun _ hz j hj ↦ hz ⟨j,by omega⟩⟩

theorem jet_concentration {S : ℕ → ℂ[X]}
    (hd : Tendsto (fun i ↦ (S i).natDegree) atTop atTop)
    (hR : ∀ᶠ i in atTop, (S i).rootSet ℂ ⊆ closedBall 0 R)
    (j : ℕ) :
    ∀ᶠ i in atTop, (zeroMeasure (jet (S i) j) : Measure ℂ) (closedBall 0 R)ᶜ = 0 := by
  filter_upwards [hd.eventually (eventually_gt_atTop j), hR] with i hi hr
  refine zeroMeasure_compl_eq_zero (by rw [natDegree_jet]; omega) ?_
  exact (jet_roots_subset _ hi.le).trans (convexHull_min hr (convex_closedBall _ _))

theorem concentration_of_convergence {μ : ProbabilityMeasure ℂ}
    {m : ℕ → ProbabilityMeasure ℂ}
    (hw : Tendsto m atTop (𝓝 μ))
    (hR : ∀ᶠ i in atTop, (m i : Measure ℂ) (closedBall 0 R)ᶜ = 0) :
    (μ : Measure ℂ) (closedBall 0 R)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr
    (support_of_eventually_closed isClosed_closedBall hw hR)) Measure.measure_compl_support

end HeunSpectralTrees.Selection
