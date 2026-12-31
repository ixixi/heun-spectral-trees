module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Disk separation of a point from a finite convex hull
-/

@[expose] public noncomputable section

open Filter Metric

namespace HeunSpectralTrees.Selection

/-- Send the center to infinity along the inward normal at a nearest point.
Only finitely many strict comparisons have to hold simultaneously. -/
theorem separating_disk {P : Set ℂ} (hP : P.Finite) (hne : P.Nonempty) {x : ℂ}
    (hx : x ∉ convexHull ℝ P) :
    ∃ a : ℂ, P ⊆ ball a ‖x-a‖ := by
  have hcv := convex_convexHull ℝ P
  obtain ⟨y, hy, hymin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.mono (subset_convexHull ℝ P)) (hP.isCompact_convexHull ℝ).isComplete hcv x
  have hv := (norm_eq_iInf_iff_real_inner_le_zero hcv hy).mp hymin
  have hxy : x ≠ y := fun h ↦ hx (h.symm ▸ hy)
  have hvpos : 0 < ‖x-y‖^2 := pow_pos (norm_sub_pos_iff.mpr hxy) _
  have hev : ∀ᶠ t : ℝ in atTop, ∀ p ∈ P,
      ‖p-(y - t • (x-y))‖ < ‖x-(y - t • (x-y))‖ := by
    refine hP.eventually_all.mpr fun p hp ↦ ?_
    filter_upwards [eventually_ge_atTop (‖p-y‖^2 / ‖x-y‖^2),
      eventually_ge_atTop (0 : ℝ)] with t hres ht
    have h1 := (div_le_iff₀ hvpos).mp hres
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht (hv p (subset_convexHull ℝ P hp))
    rw [show p - (y - t • (x-y)) = t • (x-y) + (p-y) by abel,
        show x - (y - t • (x-y)) = t • (x-y) + (x-y) by abel]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖p-y‖]
  obtain ⟨t, ht⟩ := hev.exists
  refine ⟨y - t • (x-y), fun p hp ↦ ?_⟩
  rw [mem_ball, dist_eq_norm]
  exact ht p hp

theorem mem_convexHull_of_mem_disks {P : Set ℂ} (hP : P.Finite) (hne : P.Nonempty) {x : ℂ}
    (h : ∀ (a : ℂ) (r : ℝ), P ⊆ ball a r → x ∈ ball a r) :
    x ∈ convexHull ℝ P := by
  by_contra hx
  obtain ⟨a,ha⟩ := separating_disk hP hne hx
  have hh := h a _ ha
  rw [mem_ball, dist_eq_norm] at hh
  exact lt_irrefl _ hh

end HeunSpectralTrees.Selection
