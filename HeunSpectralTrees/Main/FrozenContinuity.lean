module

public import HeunSpectralTrees.Main.Averaged
public import HeunSpectralTrees.Selection.Weak
public import Mathlib.Topology.Instances.Matrix

/-! # Continuity of the finite Toeplitz laws, without selecting eigenvalue branches -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology MeasureTheory Metric Polynomial Selection
open scoped ENNReal

variable {k : ℕ} (A : Operator k)

theorem frozen_zeroMeasure (τ : ℂ) (n : ℕ) :
    A.frozenMeasure τ n = zeroMeasure (A.frozen τ n).charpoly := by
  have hd : (A.frozen τ n).charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  apply Subtype.ext
  change ((n : ℝ≥0∞) + 1)⁻¹ • pointMasses (A.frozen τ n).charpoly.roots =
    (zeroMeasure (A.frozen τ n).charpoly : Measure ℂ)
  rw [zeroMeasure_eq (by omega), hd, Nat.cast_add, Nat.cast_one]

theorem frozen_logKernel (τ : ℂ) (n : ℕ) {z : ℂ}
    (hz : (A.frozen τ n).charpoly.eval z ≠ 0) :
    logKernel (A.frozenMeasure τ n) z =
      Real.log ‖(A.frozen τ n).charpoly.eval z‖ / ((n : ℝ)+1) := by
  have hm := Matrix.charpoly_monic (A.frozen τ n)
  have hd : (A.frozen τ n).charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have h := log_eval_div_leadingCoeff (S := (A.frozen τ n).charpoly) (by omega) hz
  rw [hm.leadingCoeff, div_one, hd, Nat.cast_add, Nat.cast_one] at h
  rw [frozen_zeroMeasure, logKernel_zeroMeasure (by omega), h,
    mul_div_cancel_left₀ _ (by positivity)]

theorem continuous_frozen_charpoly (z : ℂ) (n : ℕ) :
    Continuous (fun x : ℝ => (A.frozen x n).charpoly.eval z) := by
  simp only [Matrix.eval_charpoly]
  have hc : Continuous (fun x : ℝ => A.frozen x n) :=
    continuous_matrix (fun _ _ => A.continuous_symbolEntry _)
  exact (continuous_const.sub hc).matrix_det

theorem continuous_frozen_measure (n : ℕ) :
    Continuous (fun x : ℝ => A.frozenMeasure x n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u hu
  have hc : Continuous (fun y : ℝ => A.rowBound y) :=
    continuous_finsetSum _ (fun d _ => (A.continuous_symbolEntry d).norm)
  have hR : ∀ᶠ i in atTop, (A.frozenMeasure (u i) n : Measure ℂ)
      (closedBall 0 (A.rowBound x+1))ᶜ = 0 := by
    have h := (hc.continuousAt.tendsto.comp hu).eventually
      (gt_mem_nhds (lt_add_one (A.rowBound x)))
    exact h.mono fun i hi => A.frozen_support _ (le_of_lt hi) n
  have hU : ∀ᵐ z ∂volume, Tendsto (fun i ↦ logKernel (A.frozenMeasure (u i) n) z)
      atTop (𝓝 (logKernel (A.frozenMeasure x n) z)) := by
    filter_upwards [ae_eval_ne_zero volume (Matrix.charpoly_monic (A.frozen x n)).ne_zero]
      with z hz
    have ht := (A.continuous_frozen_charpoly z n).continuousAt.tendsto.comp hu
    rw [frozen_logKernel _ _ _ hz]
    exact (((ht.norm.log (norm_ne_zero_iff.mpr hz)).div_const _).congr'
      ((ht.eventually (eventually_ne_nhds hz)).mono fun i hi =>
        (A.frozen_logKernel _ _ hi).symm))
  obtain ⟨σ,hσ,he⟩ := weak_of_ae_logKernel_limit hR hU
  have hν := A.frozen_support (x:ℂ) (le_of_lt (lt_add_one (A.rowBound x))) n
  have h := eq_of_ae_logKernel_eq (concentration_of_convergence hσ hR) hν he
  rw [h] at hσ
  exact hσ

end HeunSpectralTrees.Operator
