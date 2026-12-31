module

public import HeunSpectralTrees.Selection.DiskControl
public import HeunSpectralTrees.Selection.Balance
import Mathlib.Tactic.FieldSimp

/-!
# Localization with varying coefficients

The cost for a lower-order coefficient tends to zero, independently of
the radius of the disk. At infinity the extra powers of the radius can
be absorbed exactly into the scaled polynomial evaluations.
-/

@[expose] public noncomputable section

open Polynomial Filter Topology

namespace HeunSpectralTrees.Selection

variable {k : ℕ}

/-- The radius-independent part of the derivative ratio estimate. -/
def rootCost (n j k : ℕ) : ℝ :=
  ∏ l ∈ Finset.Ico j k, (2 : ℝ) / ((n-l : ℕ) : ℝ)

theorem rootCost_mul_pow (n j k : ℕ) (R : ℝ) :
    (∏ l ∈ Finset.Ico j k, (2 * R / ((n-l : ℕ) : ℝ))) = rootCost n j k * R^(k-j) := by
  simp_rw [mul_div_right_comm (2 : ℝ) R]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, rootCost]

theorem tendsto_rootCost {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {j : ℕ} (hj : j < k) :
    Tendsto (fun i ↦ rootCost (n i) j k) atTop (𝓝 0) := by
  have h₀ : (∏ _l ∈ Finset.Ico j k, (0 : ℝ)) = 0 := by
    rw [Finset.prod_const, Nat.card_Ico, zero_pow (Nat.sub_ne_zero_of_lt hj)]
  rw [← h₀]
  refine tendsto_finsetProd _ fun l _ ↦ ?_
  have hsub : Tendsto (fun i ↦ n i - l) atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [hn.eventually (eventually_ge_atTop (m+l))] with i hi
    omega
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsub)

/-- Normalize by the maximal allowed degree even if the actual degree drops. -/
theorem tendsto_scaled_eval {p : ℕ → ℂ[X]} {q : ℂ[X]} {d : ℕ} {z : ℕ → ℂ}
    (hp : ∀ i, (p i).natDegree ≤ d)
    (hc : ∀ l ≤ d, Tendsto (fun i ↦ (p i).coeff l) atTop (𝓝 (q.coeff l)))
    (hz : Tendsto (fun i ↦ ‖z i‖) atTop atTop) :
    Tendsto (fun i ↦ (p i).eval (z i) / (z i)^d) atTop (𝓝 (q.coeff d)) := by
  have hinv : Tendsto (fun i ↦ (z i)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact tendsto_inv_atTop_zero.comp hz
  have hzero : ∑ l ∈ Finset.range (d+1), q.coeff l * (0 : ℂ)^(d-l) = q.coeff d := by
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
    · simp
    · intro l hl hld
      have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle hld)), mul_zero]
  have hlim : Tendsto (fun i ↦ ∑ l ∈ Finset.range (d+1),
        (p i).coeff l * ((z i)⁻¹)^(d-l)) atTop (𝓝 (q.coeff d)) := by
    conv_rhs => rw [← hzero]
    exact tendsto_finsetSum _ fun l hl ↦
      (hc l (Nat.le_of_lt_succ (Finset.mem_range.mp hl))).mul (hinv.pow _)
  refine hlim.congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
  have hi' := norm_pos_iff.mp hi
  conv_rhs => rw [(p i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hp i))]
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [eval_mul, eval_C, eval_pow, eval_X, inv_pow, pow_sub₀ _ hi' hle]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem extremal_scaled_bound {A : Operator k} {S : ℂ[X]} {z b t : ℂ}
    (hk : k ≤ S.natDegree) (he : A.differential S = b • ((X - C t) * S))
    (hz : S.eval z = 0) (hz₀ : z ≠ 0)
    (hdisk : S.rootSet ℂ ⊆ Metric.closedBall 0 ‖z‖) :
    ‖(A.Q k).eval z / z^(k+1)‖ ≤ ∑ j ∈ (Finset.Icc 1 k).erase k,
      ‖(A.Q j).eval z / z^(j+1)‖ * rootCost S.natDegree j k := by
  have h := extremal_leading_bound (a := 0) hk he hz (by simpa only [sub_zero] using hdisk)
  simp only [sub_zero, rootCost_mul_pow] at h
  have hr := norm_pos_iff.mpr hz₀
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hr _), Finset.sum_mul]
  refine h.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjk := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
  have hpow : ‖z‖^(k+1) = ‖z‖^(k-j) * ‖z‖^(j+1) := by
    rw [← pow_add, show k-j+(j+1) = k+1 by omega]
  rw [hpow, norm_div, norm_pow]
  exact le_of_eq (by field_simp)

end HeunSpectralTrees.Selection
