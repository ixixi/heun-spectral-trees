module

public import HeunSpectralTrees.Selection.Ratios
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Tactic.Linarith

/-!
# A closed-disk estimate for the derivative jet

The center of the disk is arbitrary. This is important for the convex hull
localization of eigenpolynomial zeros.
-/

@[expose] public noncomputable section

open Polynomial

namespace HeunSpectralTrees.Selection

variable {S : ℂ[X]} {a z x : ℂ}

theorem half_plane_bound (hx : ‖x-a‖ ≤ ‖z-a‖) (hne : z ≠ x) :
    (1 : ℝ) / 2 ≤ ((z-a) / (z-x)).re := by
  let w := (z-a) / (z-x)
  have h1 : w - 1 = (x-a) / (z-x) := by
    unfold w
    rw [div_sub_one (sub_ne_zero.mpr hne)]
    congr 1
    abel
  have h2 : ‖w-1‖ ≤ ‖w‖ := by
    rw [h1, norm_div]
    exact (div_le_div_of_nonneg_right hx (norm_nonneg (z-x))).trans_eq (norm_div _ _).symm
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at h3
  change 1 / 2 ≤ w.re
  linarith

private theorem re_sum_bound (m : Multiset ℂ)
    (h : ∀ x ∈ m, ‖x-a‖ ≤ ‖z-a‖ ∧ z ≠ x) :
    (m.card : ℝ) / 2 ≤ ((z-a) * (m.map fun x ↦ 1 / (z-x)).sum).re := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    have hl := h x (Multiset.mem_cons_self x m)
    have hr := ih (fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.map_cons,
        Multiset.sum_cons, mul_add, mul_one_div, Complex.add_re]
    linarith [half_plane_bound hl.1 hl.2]

/-- Includes the case where z itself is a root. -/
theorem extremal_step (hdisk : S.rootSet ℂ ⊆ Metric.closedBall a ‖z-a‖) :
    (S.natDegree : ℝ) * ‖S.eval z‖ ≤ 2 * ‖z-a‖ * ‖S.derivative.eval z‖ := by
  by_cases hz : S.eval z = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  have hs : S ≠ 0 := by intro he; exact hz (by rw [he, eval_zero])
  have hx (x : ℂ) (h : x ∈ S.roots) : ‖x-a‖ ≤ ‖z-a‖ ∧ z ≠ x := by
    have h0 : S.eval x = 0 := (mem_roots hs).mp h
    have h1 : x ∈ S.rootSet ℂ := by
      rw [mem_rootSet, coe_aeval_eq_eval]
      exact ⟨hs, h0⟩
    exact ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using hdisk h1,
      fun hzx ↦ hz (hzx.symm ▸ h0)⟩
  have h := (re_sum_bound S.roots hx).trans (Complex.re_le_norm _)
  rw [← (IsAlgClosed.splits S).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits S).eval_derivative_div_eval_of_ne_zero hz, norm_mul, norm_div,
    ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr hz)] at h
  linarith

theorem jet_roots_subset (S : ℂ[X]) {j : ℕ} (hj : j ≤ S.natDegree) :
    (jet S j).rootSet ℂ ⊆ convexHull ℝ (S.rootSet ℂ) := by
  induction j with
  | zero => rw [jet_zero]; exact subset_convexHull ℝ _
  | succ j ih =>
    have hpos : 0 < (jet S j).degree := by
      rw [← natDegree_pos_iff_degree_pos, natDegree_jet]
      omega
    rw [jet_succ]
    exact (rootSet_derivative_subset_convexHull_rootSet hpos).trans
      (convexHull_min (ih (by omega)) (convex_convexHull ℝ _))

theorem jet_step {j : ℕ} (hj : j < S.natDegree)
    (hdisk : S.rootSet ℂ ⊆ Metric.closedBall a ‖z-a‖) :
    ‖(jet S j).eval z‖ ≤
      (2 * ‖z-a‖ / ((S.natDegree - j : ℕ) : ℝ)) * ‖(jet S (j+1)).eval z‖ := by
  have h := extremal_step ((jet_roots_subset S hj.le).trans
    (convexHull_min hdisk (convex_closedBall _ _)))
  have hp : 0 < ((S.natDegree - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [natDegree_jet] at h
  rw [jet_succ, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact h

theorem jet_product_bound {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ S.natDegree)
    (hdisk : S.rootSet ℂ ⊆ Metric.closedBall a ‖z-a‖) :
    ‖(jet S j).eval z‖ ≤
      (∏ l ∈ Finset.Ico j k, (2 * ‖z-a‖ / ((S.natDegree - l : ℕ) : ℝ))) *
      ‖(jet S k).eval z‖ := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    rw [Finset.prod_Ico_succ_top hjk, mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (jet_step hk hdisk)
      (Finset.prod_nonneg (fun _ _ ↦ by positivity)))

end HeunSpectralTrees.Selection
