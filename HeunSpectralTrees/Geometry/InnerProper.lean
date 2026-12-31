module

public import HeunSpectralTrees.Geometry.InnerMetric
public import HeunSpectralTrees.Geometry.PlaneDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Properness of the scaled inner metric -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k m : ℕ} {R : ℝ} {z : ℂ}

theorem inner_multiplicity (hm : m < k) (z : ℂ) :
    ((X:Polynomial ℂ)^m).rootMultiplicity z < k := by
  have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd ((X:Polynomial ℂ)^m) z)
    (pow_ne_zero _ X_ne_zero)
  rw [natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_X_pow] at h
  exact h.trans_lt hm

theorem inner_exit_cost (hk : 0 < k) (hm : m < k) (hR : 4 < R) (hz : R ≤ ‖z‖) :
    R ^ (-((m:ℝ)*(1/(k:ℝ)))+1) / 4 ≤ distanceTo k (X^m) 1 1 {z} := by
  let p := -((m:ℝ)*(1/(k:ℝ)))
  have hp : p ≤ 0 := neg_nonpos.mpr (by positivity)
  have hr : 0 < R := by linarith
  have he : R/2 ≤ ‖z-1‖ := by
    have h := norm_sub_triangle z 1 0
    rw [sub_zero,sub_zero,norm_one] at h
    linarith
  have hlow (y : ℂ) (hy : R/4 < ‖y-1‖) (hy' : ‖y-1‖ < R/2) :
      R^p ≤ density k (X^m) 1 y := by
    have h₁ : ‖y‖ ≤ R := by
      have h := norm_sub_triangle y 1 0
      rw [sub_zero,sub_zero,norm_one] at h
      linarith
    have h₂ : 0 < ‖y‖ := by
      have h := norm_sub_le y 1
      rw [norm_one] at h
      linarith
    rw [inner_density]
    apply (Real.rpow_le_rpow_of_nonpos h₂ h₁ hp).trans
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.one_le_rpow (by linarith) (by positivity))
  apply le_csInf (plane_pathCosts_nonempty hk (pow_ne_zero _ X_ne_zero)
    (inner_multiplicity hm) 1 1 z)
  intro c hc
  have h := crossing_cost (by linarith : 0 ≤ R/4) (Real.rpow_nonneg hr.le p) he hlow hc
  change R^(p+1) / 4 ≤ c
  rw [Real.rpow_add hr,Real.rpow_one]
  linarith

theorem inner_distance_bound (hk : 0 < k) (hm : m < k) (B : ℝ) :
    ∃ R > (0:ℝ), ∀ z, distanceTo k (X^m) 1 1 {z} ≤ B → ‖z‖ ≤ R := by
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (4:ℝ)).and
    ((tendsto_rpow_atTop (chord_exponent_pos hk hm)).eventually
      (eventually_gt_atTop (4*B)))).exists
  refine ⟨R,by linarith,fun z hz => le_of_not_gt fun he => ?_⟩
  linarith [inner_exit_cost hk hm hR he.le]

theorem inner_ball_compact (hk : 0 < k) (hm : m < k) (B : ℝ) :
    IsCompact {z | distanceTo k (X^m) 1 1 {z} ≤ B} := by
  obtain ⟨R,_,hr⟩ := inner_distance_bound hk hm B
  have hc : Continuous (fun z => distanceTo k (X^m) 1 1 {z}) :=
    (plane_continuous_distanceTo hk (pow_ne_zero _ X_ne_zero)
      (inner_multiplicity hm) 1).comp (continuous_const.prodMk continuous_id)
  exact (isCompact_closedBall (0:ℂ) R).of_isClosed_subset (isClosed_le hc continuous_const)
    (fun z hz => mem_closedBall.mpr (by rw [dist_zero_right]; exact hr z hz))

end HeunSpectralTrees.Geometry
