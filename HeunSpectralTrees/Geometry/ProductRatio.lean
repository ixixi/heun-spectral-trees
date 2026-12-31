module

public import HeunSpectralTrees.Geometry.Labelled
public import HeunSpectralTrees.Geometry.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparing the densities away from all marked points -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {ξ η : Fin (k+1) → ℂ} {a u z : ℂ} {e r C : ℝ}

theorem product_ratio (hk : 0 < k) (hC : 1 ≤ C)
    (hξ : ∀ i, z ≠ ξ i) (hη : ∀ i, z ≠ η i)
    (h : ∀ i, ‖z-ξ i‖ ≤ C * ‖z-η i‖) (hu : ‖z-u‖ ≤ C * ‖z-a‖) :
    density k (rootPolynomial η) u z ≤
      C^(k+2) * density k (rootPolynomial ξ) a z := by
  have hp := zero_lt_one.trans_le hC
  have h₁ : 0 < ‖(rootPolynomial ξ).eval z‖ := norm_pos_iff.mpr (by
    rw [eval_rootPolynomial]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hξ i))
  have h₂ : 0 < ‖(rootPolynomial η).eval z‖ := norm_pos_iff.mpr (by
    rw [eval_rootPolynomial]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hη i))
  have hl : ‖(rootPolynomial ξ).eval z‖ ≤ C^(k+1) * ‖(rootPolynomial η).eval z‖ := by
    rw [eval_rootPolynomial,eval_rootPolynomial,norm_prod,norm_prod]
    have hh := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (z-ξ i))
      (fun i _ => h i)
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hh
  have hd : ‖(z-u)/(rootPolynomial η).eval z‖ ≤
      C^(k+2) * ‖(z-a)/(rootPolynomial ξ).eval z‖ := by
    rw [norm_div,norm_div,← mul_div_assoc,div_le_div_iff₀ h₂ h₁]
    refine (mul_le_mul hu hl h₁.le (by positivity)).trans_eq ?_
    rw [pow_succ C (k+1)]
    ring
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : 1 / (k:ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one hk' |>.trans (by simp)
  apply (Real.rpow_le_rpow (norm_nonneg _) hd (by positivity : 0 ≤ 1/(k:ℝ))).trans
  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ hC) ha)
    (density_nonneg _ _ _ _)

theorem pow_gain (n : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1+r)^n ≤ 1+(2^n - 1)*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have h : 0 ≤ (2:ℝ)^n - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
    linarith [mul_nonneg (mul_nonneg h hr) (sub_nonneg.mpr hr')]

/-- Each factor contributes an error dying off inversely with distance
from the fixed origin a. The estimate works in both directions. -/
theorem mark_ratio (a z : ℂ) (hr : 0 < r) (he : 0 < e) :
    ∀ᶠ v in 𝓝 z, ∀ x : ℂ, r < ‖x-z‖ →
      ∀ᶠ y in 𝓝 x, let K := 1+e/(1+‖x-a‖)
        y ≠ z ∧ y ≠ v ∧ ‖y-v‖ ≤ K*‖y-z‖ ∧ ‖y-z‖ ≤ K*‖y-v‖ := by
  let B := 1+(1+‖z-a‖)/r
  have hB : 0 < B := by unfold B; positivity
  have hδ : 0 < min (r/4) (e/(2*B)) := by positivity
  filter_upwards [ball_mem_nhds z hδ] with v hv x hx
  rw [mem_ball,dist_eq_norm] at hv
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv
  have hh : 1+‖x-a‖ ≤ B*‖x-z‖ := by
    have h : 1+‖z-a‖ ≤ (1+‖z-a‖)/r*‖x-z‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left hx.le (by positivity)
    unfold B
    linarith [norm_sub_triangle x z a]
  have hc : ContinuousAt (fun y => ‖y-z‖) x :=
    (continuousAt_id.sub continuousAt_const).norm
  filter_upwards [hc.eventually (lt_mem_nhds
    (show 3*‖x-z‖/4 < ‖x-z‖ by linarith))] with y hy
  have hz₁ : ‖x-z‖ ≤ 2*‖y-z‖ := by linarith
  have hz₂ : ‖x-z‖ ≤ 2*‖y-v‖ := by linarith [norm_sub_triangle y v z]
  have hsmall (w : ℂ) (hw : ‖x-z‖ ≤ 2*‖y-w‖) : ‖v-z‖ ≤ e/(1+‖x-a‖)*‖y-w‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+‖x-a‖)]
    have hle : 1+‖x-a‖ ≤ 2*B*‖y-w‖ := by
      linarith [mul_le_mul_of_nonneg_left hw hB.le]
    apply (mul_le_mul_of_nonneg_left hle (norm_nonneg (v-z))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hv₂.le) (norm_nonneg _)
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp (by linarith)),
    sub_ne_zero.mp (norm_pos_iff.mp (by linarith)),?_,?_⟩
  · have h := norm_sub_triangle y z v
    rw [norm_sub_rev z v] at h
    linarith [hsmall z hz₁]
  · linarith [norm_sub_triangle y v z,hsmall v hz₂]

end HeunSpectralTrees.Geometry
