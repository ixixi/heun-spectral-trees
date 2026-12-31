module

public import HeunSpectralTrees.Geometry.LocalCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Small metric disks uniformly in the moving mark -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t u z w : ℂ} {ε : ℝ}

theorem norm_sub_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

/-- The small-disk bound is uniform for all marks in a prescribed
bounded ball. A single more distant reference mark dominates the
cost of every sufficiently short curve. -/
theorem uniform_disk (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z : ℂ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℂ, ‖u-t‖ ≤ 1 → ∀ w : ℂ, ‖w-z‖ ≤ r →
      distanceTo k Q u z {w} < ε := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  let A := ‖z-t‖ + 3
  let b := z + (A:ℂ)
  have hab : ‖b-z‖ = A := by
    rw [show b-z = (A:ℂ) from add_sub_cancel_left _ _,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by unfold A; positivity)]
  obtain ⟨δ,hδ,hexit⟩ := positive_exit_cost k hQ b z zero_lt_one
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff.mp
    ((distanceTo_tendsto_zero hk hQ b z (hm z)).eventually (gt_mem_nhds (lt_min hδ hε)))
  refine ⟨r/2,half_pos hr,fun u hu w hw => ?_⟩
  obtain ⟨hw',hsmall⟩ := lt_min_iff.mp (hnear (show dist w z < r by
    rw [dist_eq_norm]; exact hw.trans_lt (half_lt_self hr)))
  have hreg (y) (hy : distanceTo k Q b z {y} < δ) :
      density k Q u y ≤ 1 * density k Q b y := by
    have hy' : ‖y-z‖ < 1 := lt_of_not_ge fun h => hy.not_ge
      (le_csInf (pathCosts_nonempty hk hd hm b z y) (hexit _ h))
    have ha := norm_sub_triangle b y z
    rw [hab,norm_sub_rev b y] at ha
    have h₁ := norm_sub_triangle y z t
    have h₂ := norm_sub_triangle y t u
    rw [norm_sub_rev t u] at h₂
    apply density_compare hk Q le_rfl
    unfold A at ha
    linarith
  exact (local_metric_compare hk hd hm le_rfl hreg hw').trans_lt (by simpa using hsmall)

theorem uniform_disk_diameter (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (t z : ℂ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℂ, ‖u-t‖ ≤ 1 → ∀ x y : ℂ, ‖x-z‖ ≤ r → ‖y-z‖ ≤ r →
      distanceTo k Q u x {y} < ε := by
  obtain ⟨r,hr,h⟩ := uniform_disk hk hd hm t z (half_pos hε)
  refine ⟨r,hr,fun u hu x y hx hy => (distanceTo_triangle hk hd hm u x z y).trans_lt ?_⟩
  rw [distanceTo_symm k Q u x z]
  exact (add_lt_add (h u hu x hx) (h u hu y hy)).trans_eq (add_halves ε)

end HeunSpectralTrees.Geometry
