module

public import HeunSpectralTrees.Selection.AELimits
public import HeunSpectralTrees.Selection.LogUniqueness
public import HeunSpectralTrees.Selection.Hausdorff

/-!
# From the determinant potential to weak convergence

The comparison applies even if the complement of the limiting support has
several components. The conclusion only uses the a.e. limit of the normalized
logarithm and a common bound for the finite spectra.
-/

@[expose] public noncomputable section

open MeasureTheory Polynomial Filter Topology Metric

namespace HeunSpectralTrees.Selection

variable {R : ℝ} {μs : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ} {U : ℂ → ℝ}

theorem ae_logKernel_eq_of_limit
    (hw : Tendsto μs atTop (𝓝 μ))
    (hR : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hU : ∀ᵐ z ∂volume, Tendsto (fun i ↦ logKernel (μs i) z) atTop (𝓝 (U z))) :
    logKernel μ =ᵐ[volume] U := by
  have hloc (_j : Unit) (n : ℕ) :
      TendstoInMeasure (volume.restrict (closedBall (0 : ℂ) n))
        (fun i ↦ logKernel (μs i)) atTop (logKernel μ) :=
    tendstoInMeasure_average_local hw (by fun_prop) locallyIntegrable_logKernel
      (concentration_of_convergence hw hR) hR n
  obtain ⟨φ,hφ,hφ'⟩ := joint_ae_subsequence (ι := Unit)
    (f := fun _ i ↦ logKernel (μs i)) (g := fun _ ↦ logKernel μ) hloc
  filter_upwards [hφ',hU] with z hz hz'
  exact tendsto_nhds_unique (hz ()) (hz'.comp hφ.tendsto_atTop)

theorem weak_of_ae_logKernel_limit
    (hR : ∀ᶠ i in atTop, (μs i : Measure ℂ) (closedBall 0 R)ᶜ = 0)
    (hU : ∀ᵐ z ∂volume, Tendsto (fun i ↦ logKernel (μs i) z) atTop (𝓝 (U z))) :
    ∃ σ : ProbabilityMeasure ℂ, Tendsto μs atTop (𝓝 σ) ∧ logKernel σ =ᵐ[volume] U := by
  have hc := compact_probabilities_on (isCompact_closedBall (0 : ℂ) R)
  obtain ⟨σ,hσ,φ,hφ,hφ'⟩ := hc.tendsto_subseq' (x := μs) hR.frequently
  have hσ' : logKernel σ =ᵐ[volume] U := ae_logKernel_eq_of_limit hφ'
    (hφ.tendsto_atTop.eventually hR) (hU.mono fun _ hz ↦ hz.comp hφ.tendsto_atTop)
  refine ⟨σ, tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_, hσ'⟩
  obtain ⟨ν,hν,κ,hκ,hκ'⟩ := hc.tendsto_subseq' (x := μs ∘ ψ) (hψ.eventually hR).frequently
  have hψκ := hψ.comp hκ.tendsto_atTop
  have hν' : logKernel ν =ᵐ[volume] U := ae_logKernel_eq_of_limit hκ'
    (hψκ.eventually hR) (hU.mono fun _ hz ↦ hz.comp hψκ)
  rw [← eq_of_ae_logKernel_eq (R := R) hν hσ (hν'.trans hσ'.symm)]
  exact ⟨κ,hκ'⟩

variable {k : ℕ} (A : Operator k)

theorem spectralMeasure_eq_zeroMeasure (n : ℕ) :
    A.spectralMeasure n = zeroMeasure (A.matrix n).charpoly := by
  have hd : (A.matrix n).charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply Subtype.ext
  change ((n : ENNReal) + 1)⁻¹ • pointMasses (A.spectralRoots n) =
    (zeroMeasure (A.matrix n).charpoly : Measure ℂ)
  rw [zeroMeasure_eq (by omega), hd, Nat.cast_add, Nat.cast_one]
  rfl

theorem ae_log_spectralMeasure :
    ∀ᵐ z ∂volume, ∀ n, logKernel (A.spectralMeasure n) z =
      Real.log ‖(A.matrix n).charpoly.eval z‖ / ((n : ℝ)+1) := by
  refine ae_all_iff.mpr fun n ↦ ?_
  have hm := Matrix.charpoly_monic (A.matrix n)
  have hd : (A.matrix n).charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  filter_upwards [ae_eval_ne_zero volume hm.ne_zero] with z hz
  have h := log_eval_div_leadingCoeff (S := (A.matrix n).charpoly) (by omega) hz
  rw [hm.leadingCoeff, div_one, hd, Nat.cast_add, Nat.cast_one] at h
  rw [spectralMeasure_eq_zeroMeasure, logKernel_zeroMeasure (by omega), h,
    mul_div_cancel_left₀ _ (by positivity)]

theorem spectral_weak_of_ae_determinant
    (hR : ∀ᶠ n in atTop, ((A.spectralRoots n).toFinset : Set ℂ) ⊆ closedBall 0 R)
    (hU : ∀ᵐ z ∂volume, Tendsto
      (fun n ↦ Real.log ‖(A.matrix n).charpoly.eval z‖ / ((n : ℝ)+1)) atTop (𝓝 (U z))) :
    ∃ σ : ProbabilityMeasure ℂ, Tendsto A.spectralMeasure atTop (𝓝 σ) ∧
      logKernel σ =ᵐ[volume] U := by
  refine weak_of_ae_logKernel_limit (R := R) ?_ ?_
  · filter_upwards [hR] with n hn
    rw [← support_spectralMeasure] at hn
    exact measure_mono_null (Set.compl_subset_compl.mpr hn) Measure.measure_compl_support
  · filter_upwards [ae_log_spectralMeasure A,hU] with z hz hz'
    exact hz'.congr fun n ↦ (hz n).symm

end HeunSpectralTrees.Selection
