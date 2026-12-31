module

public import HeunSpectralTrees.Periods.PFSystem
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A uniform Lipschitz constant on an ordinary disk -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Finset Filter Metric
open scoped Topology

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {U : Set ℂ}

theorem pf_coeff_diff (k : ℕ) (Q : ℂ[X]) (j : ℕ) :
    Differentiable ℂ (pfCoeff k Q j) :=
  (differentiable_const _).mul (derivative^[j] Q).differentiable

theorem pf_system_diff (hk : 2 ≤ k) (hQ : ∀ z ∈ U, Q.eval z ≠ 0)
    (g : ℂ → Fin k → ℂ) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun z => pfSystem k Q z (g z)) U := by
  have h₁ := differentiableOn_pi.mp hg
  have h₂ (j : ℕ) : DifferentiableOn ℂ (fun z => pfCoordinate (g z) j) U := by
    by_cases h : j < k
    · simp only [pfCoordinate,dite_eq_left h]
      exact h₁ _
    · simp only [pfCoordinate,dite_eq_right h]
      exact differentiableOn_const _
  have h₃ : DifferentiableOn ℂ (fun z => pfRest k Q z (g z)) U := by
    unfold pfRest
    exact DifferentiableOn.fun_sum fun i _ =>
      (pf_coeff_diff _ _ _).differentiableOn.mul (h₂ _)
  rw [differentiableOn_pi]
  intro i
  by_cases h : i.val+1 < k
  · simp only [pfSystem,dite_eq_left h]
    exact h₁ _
  simp only [pfSystem,dite_eq_right h]
  exact ((differentiableOn_const _).sub h₃).div (pf_coeff_diff _ _ _).differentiableOn
    (fun z hz => pf_leading hk (hQ z hz))

def pfBound (k : ℕ) (Q : ℂ[X]) (z : ℂ) :=
  1 + ‖-1/((k:ℂ)-1) / pfCoeff k Q 0 z‖ +
    (∑ j ∈ range k, ‖pfCoeff k Q (j+1) z‖) / ‖pfCoeff k Q 0 z‖

theorem pf_bound_continuous (hk : 2 ≤ k) (ht : Q.eval t ≠ 0) :
    ContinuousAt (pfBound k Q) t := by
  have hc (j : ℕ) := (pf_coeff_diff k Q j).continuous.continuousAt (x := t)
  exact (continuousAt_const.add (continuousAt_const.div (hc 0) (pf_leading hk ht)).norm).add
    ((continuous_finsetSum _ fun j _ => (pf_coeff_diff k Q (j+1)).continuous.norm).continuousAt.div (hc 0).norm
       (norm_ne_zero_iff.mpr (pf_leading hk ht)))

theorem pf_system_bounds (k : ℕ) (Q : ℂ[X]) (z : ℂ) :
    1 ≤ pfBound k Q z ∧ ‖pfSystem k Q z 0‖ ≤ pfBound k Q z ∧
    ∀ x y, ‖pfSystem k Q z x - pfSystem k Q z y‖ ≤ pfBound k Q z * ‖x-y‖ := by
  let S := ∑ j ∈ range k, ‖pfCoeff k Q (j+1) z‖
  have hs : 0 ≤ S / ‖pfCoeff k Q 0 z‖ := by unfold S; positivity
  have h₁ : 1 ≤ pfBound k Q z := by
    unfold pfBound
    unfold S at hs
    linarith [norm_nonneg (-1/((k:ℂ)-1) / pfCoeff k Q 0 z)]
  have h₀ : 0 ≤ pfBound k Q z := le_trans zero_le_one h₁
  refine ⟨h₁,?_,?_⟩
  · rw [pi_norm_le_iff_of_nonneg h₀]
    intro i
    have hz : pfRest k Q z 0 = 0 := by simp [pfRest,pfCoordinate]
    rw [pfSystem]
    split
    · exact (norm_zero.trans_le h₀)
    rw [hz,sub_zero]
    unfold pfBound
    unfold S at hs
    linarith
  intro x y
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg h₀ (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply,pfSystem,pfSystem]
  split
  · exact (norm_le_pi_norm (x-y) _).trans (le_mul_of_one_le_left (norm_nonneg _) h₁)
  rw [← sub_div,sub_sub_sub_cancel_left,norm_div,norm_sub_rev]
  have hr : ‖pfRest k Q z x - pfRest k Q z y‖ ≤ S*‖x-y‖ := by
    rw [pfRest,pfRest,← sum_sub_distrib]
    unfold S
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← mul_sub,norm_mul,pfCoordinate,pfCoordinate]
    have h : k-(j+1) < k := by have := mem_range.mp hj; omega
    rw [dite_eq_left h,dite_eq_left h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) _) (norm_nonneg _)
  refine (div_le_div_of_nonneg_right hr (norm_nonneg _)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)

end HeunSpectralTrees.Periods
