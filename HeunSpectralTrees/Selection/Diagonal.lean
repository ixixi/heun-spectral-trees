module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# One subsequence for locally converging integral kernels
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace HeunSpectralTrees.Selection

/-- The measures on the testing disks are finite, but volume on the whole
plane is infinite. A diagonal Borel–Cantelli argument works on the whole plane. -/
theorem joint_ae_subsequence {ι E : Type*} [Finite ι] [PseudoEMetricSpace E]
    {f : ι → ℕ → ℂ → E} {g : ι → ℂ → E}
    (h : ∀ j : ι, ∀ n : ℕ,
      TendstoInMeasure (volume.restrict (closedBall (0 : ℂ) n)) (f j) atTop (g j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂volume, ∀ j, Tendsto (fun i ↦ f j (φ i) z) atTop (𝓝 (g j z)) := by
  let δ (n : ℕ) := (2 : ℝ≥0∞)⁻¹ ^ n
  let D (n : ℕ) := closedBall (0 : ℂ) n
  let B (j : ι) (n i : ℕ) := {z | δ n ≤ edist (f j i z) (g j z)} ∩ D n
  have hev (n : ℕ) : ∀ᶠ i in atTop, ∀ j, volume (B j n i) ≤ δ n := by
    refine eventually_all.mpr fun j ↦ ?_
    have hδ : 0 < δ n := by
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    have hm := (h j n (δ n) hδ).eventually_le_const hδ
    simpa only [B, D, Measure.restrict_apply' measurableSet_closedBall] using hm
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_eventually hev
  refine ⟨φ,hφ,ae_all_iff.mpr fun j ↦ ?_⟩
  have hsum : (∑' n, volume (B j n (φ n))) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ hφ' n j)
    simpa only [δ, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      using (ENNReal.ofNat_ne_top (n := 2))
  filter_upwards [ae_eventually_notMem hsum] with z hz
  refine EMetric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m,hm⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz
  obtain ⟨R,hR⟩ := exists_nat_gt ‖z‖
  refine ⟨max N (max m R), fun i hi ↦ ?_⟩
  have hD : z ∈ D i := by
    change z ∈ closedBall (0 : ℂ) (i : ℝ)
    rw [mem_closedBall, dist_zero_right]
    exact hR.le.trans (Nat.cast_le.mpr (by omega))
  have hsmall : edist (f j (φ i) z) (g j z) < δ i :=
    lt_of_not_ge fun hbad ↦ hN i (by omega) ⟨hbad,hD⟩
  have hle : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  exact hsmall.trans_le ((pow_le_pow_right_of_le_one' hle
    (show m ≤ i by omega)).trans hm.le)

end HeunSpectralTrees.Selection
