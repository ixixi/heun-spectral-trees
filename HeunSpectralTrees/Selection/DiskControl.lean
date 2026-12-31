module

public import HeunSpectralTrees.Selection.Extremal
public import HeunSpectralTrees.Selection.Multiplicity

/-!
# The leading coefficient at an extremal eigenpolynomial root
-/

@[expose] public noncomputable section

open Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {A : Operator k} {S : ℂ[X]} {a z b t : ℂ}

theorem top_jet_ne_zero (hk : k ≤ S.natDegree)
    (he : A.differential S = b • ((X - C t) * S))
    (hdisk : S.rootSet ℂ ⊆ Metric.closedBall a ‖z-a‖) (hq : (A.Q k).eval z ≠ 0) :
    (jet S k).eval z ≠ 0 := by
  have hs : S ≠ 0 := by
    intro h
    have := A.pos.trans_le hk
    simp [h] at this
  have hm := multiplicity_lt_order hs he hq
  have h := jet_product_bound hm.le hk hdisk
  intro hz
  rw [hz, norm_zero, mul_zero] at h
  exact (not_lt_of_ge h) (norm_pos_iff.mpr (eval_jet_multiplicity_ne_zero hs z))

/-- This estimate is also valid at a zero of the leading coefficient. -/
theorem extremal_leading_bound (hk : k ≤ S.natDegree)
    (he : A.differential S = b • ((X - C t) * S)) (hz : S.eval z = 0)
    (hdisk : S.rootSet ℂ ⊆ Metric.closedBall a ‖z-a‖) :
    ‖(A.Q k).eval z‖ ≤ ∑ j ∈ (Finset.Icc 1 k).erase k,
      ‖(A.Q j).eval z‖ * ∏ l ∈ Finset.Ico j k,
        (2 * ‖z-a‖ / ((S.natDegree - l : ℕ) : ℝ)) := by
  by_cases hq : (A.Q k).eval z = 0
  · rw [hq, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hn := norm_pos_iff.mpr (top_jet_ne_zero hk he hdisk hq)
  have h := congrArg (eval z) he
  rw [Operator.differential, eval_finsetSum, eval_smul, eval_mul, hz, mul_zero, smul_zero,
    ← Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨A.pos, le_rfl⟩)] at h
  have hh := congrArg (fun x : ℂ ↦ ‖x‖) (eq_neg_of_add_eq_zero_right h)
  rw [eval_mul, norm_mul, norm_neg] at hh
  refine (mul_le_mul_iff_left₀ hn).mp ?_
  rw [Finset.sum_mul]
  refine hh.le.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_))
  have hjk : j ≤ k := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).2
  rw [eval_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (jet_product_bound hjk hk hdisk) (norm_nonneg _)

end HeunSpectralTrees.Selection
