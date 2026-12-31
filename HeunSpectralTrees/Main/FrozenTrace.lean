module

public import HeunSpectralTrees.Main.Frozen
public import HeunSpectralTrees.Band.Moments

/-! # Moments of the frozen spectral laws with algebraic multiplicity -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Polynomial

variable {k : ℕ} (A : Operator k) (τ : ℂ)

def boundary (n m k : ℕ) :=
  Finset.univ.filter (fun i : Fin (n+1) => i.val < m ∨ n - i.val < m*k)

theorem boundary_card (n m k : ℕ) : (boundary n m k).card ≤ m + m*k := by
  let code (i : Fin (n+1)) := if i.val < m then i.val else m + (n-i.val)
  suffices (boundary n m k).card ≤ (Finset.range (m + m*k)).card by simpa using this
  apply Finset.card_le_card_of_injOn code
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    unfold code
    split <;> omega
  · intro i _ j _ h
    unfold code at h
    split_ifs at h <;> omega

theorem frozen_trace_bound (n m : ℕ) :
    ‖(A.frozen τ n ^ m).trace - ((n : ℂ)+1) * (A.symbol τ ^ m).coeff 0‖ ≤
      ((m + m*k : ℕ) : ℝ) * (A.rowBound τ ^ m + ‖(A.symbol τ ^ m).coeff 0‖) := by
  let d := fun i : Fin (n+1) => (A.frozen τ n ^ m) i i - (A.symbol τ ^ m).coeff 0
  have hs : (∑ i, d i) = (A.frozen τ n ^ m).trace -
      ((n : ℂ)+1) * (A.symbol τ ^ m).coeff 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Matrix.trace, Matrix.diag_apply]
  have hm : (∑ i ∈ boundary n m k, d i) = ∑ i, d i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    dsimp only [d]
    rw [A.frozen_power_interior τ m i i (by omega) (by omega), sub_self, neg_zero, sub_self]
  have hb (i : Fin (n+1)) : ‖d i‖ ≤ A.rowBound τ ^ m + ‖(A.symbol τ ^ m).coeff 0‖ :=
    (norm_sub_le _ _).trans (add_le_add (A.frozen_power_bound τ m i i) le_rfl)
  have hp : 0 ≤ A.rowBound τ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [← hs, ← hm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (boundary_card n m k)) (by positivity)

theorem frozen_moment_limit (m : ℕ) :
    Tendsto (fun n : ℕ => (((A.frozen τ n).charpoly.roots.map fun z => z^m).sum /
      ((n : ℂ)+1))) atTop (𝓝 ((A.symbol τ ^ m).coeff 0)) := by
  simp_rw [← trace_power]
  let R := ((m + m*k : ℕ) : ℝ) * (A.rowBound τ ^ m + ‖(A.symbol τ ^ m).coeff 0‖)
  have hz : Tendsto (fun n : ℕ => R / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds (x := R)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  refine lt_of_le_of_lt ?_ hn
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hc : ‖(n : ℂ)+1‖ = (n:ℝ)+1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  have hne : (n : ℂ)+1 ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hp)
  rw [dist_eq_norm, show (A.frozen τ n ^ m).trace / ((n : ℂ)+1) - (A.symbol τ ^ m).coeff 0 =
      ((A.frozen τ n ^ m).trace - ((n : ℂ)+1) * (A.symbol τ ^ m).coeff 0) / ((n : ℂ)+1)
      by rw [sub_div, mul_div_cancel_left₀ _ hne], norm_div, hc]
  exact div_le_div_of_nonneg_right (A.frozen_trace_bound τ n m) hp.le

end HeunSpectralTrees.Operator
