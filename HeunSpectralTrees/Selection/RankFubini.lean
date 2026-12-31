module

public import HeunSpectralTrees.Selection.RankDecay
public import HeunSpectralTrees.Selection.ChartDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Absolute integrability of the planar tests against an infinite ray
-/

@[expose] public noncomputable section

open Polynomial MeasureTheory Filter Topology Metric Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t w : ℂ} {γ : ℝ → ℂ}

theorem translated_product_integrable (hγ : Continuous γ)
    {g : ℂ → ℝ} (hg : Measurable g) (hi : Integrable g volume)
    {h : ℝ → ℝ} (hm : Measurable h) (hj : IntegrableOn h (Ioi 0)) :
    Integrable (fun p : ℂ × ℝ ↦ g (p.1-γ p.2) * h p.2) (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (by apply Measurable.aestronglyMeasurable; fun_prop)]
  constructor
  · exact .of_forall fun s ↦
      ((measurePreserving_sub_right volume (γ s)).integrable_comp_of_integrable hi).mul_const (h s)
  · simp_rw [norm_mul,integral_mul_const,integral_sub_right_eq_self (fun x ↦ ‖g x‖)]
    exact hj.norm.const_mul _

def unitPole : ℂ → ℝ := (closedBall 0 1).indicator (fun z : ℂ ↦ ‖z‖⁻¹)

theorem unitPole_bound (z : ℂ) : ‖z‖⁻¹ ≤ 1 + unitPole z ∧ 0 ≤ unitPole z := by
  unfold unitPole
  by_cases hz : z ∈ closedBall (0:ℂ) 1
  · rw [indicator_of_mem hz]
    exact ⟨le_add_of_nonneg_left zero_le_one, by positivity⟩
  rw [indicator_of_notMem hz,add_zero]
  rw [mem_closedBall,dist_zero_right] at hz
  exact ⟨inv_le_one_of_one_le₀ (le_of_not_ge hz),le_rfl⟩

theorem ray_test_bound (x z w q : ℂ) (hx : x ≠ w) {C : ℝ} (hc : ‖z-w‖*‖q‖ ≤ C) :
    ‖1 / (z-x) * q‖ ≤
      (1+‖z-w‖) * ‖q‖ * ‖1 / (x-w)‖ + C * unitPole (z-x) * ‖1 / (x-w)‖ := by
  have hh := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have ha := norm_sub_le_norm_sub_add_norm_sub x z w
  rw [norm_sub_rev x z] at ha
  rw [norm_mul,one_div,norm_inv,one_div,norm_inv,← add_mul,← div_eq_mul_inv,le_div_iff₀ hh]
  have h := mul_le_mul_of_nonneg_left ha (mul_nonneg (inv_nonneg.mpr (norm_nonneg (z-x))) (norm_nonneg q))
  have hl : ‖z-x‖⁻¹ * ‖z-x‖ ≤ 1 := by
    by_cases hzx : z = x
    · simp [hzx]
    exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzx))).le
  have h₁ := mul_le_mul_of_nonneg_right hl (norm_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_left (unitPole_bound (z-x)).1
    (mul_nonneg (norm_nonneg (z-w)) (norm_nonneg q))
  have h₃ := mul_le_mul_of_nonneg_right hc (unitPole_bound (z-x)).2
  linarith

theorem ray_test_integrable (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (hw : w ∉ range γ)
    {q : ℂ → ℂ} (hq : Continuous q) (hc : HasCompactSupport q) :
    Integrable (fun p : ℂ × ℝ ↦ 1/(p.1-γ p.2)*q p.1)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hcont := hγ.2.1
  have hi := ray_moment_integrable hγ hk hd hQ hm hw
  have hb : Integrable unitPole volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (locallyIntegrable_invNorm.integrableOn_isCompact (isCompact_closedBall _ _))
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn
    (show Continuous (fun z ↦ ‖z-w‖ * ‖q z‖) by fun_prop).continuousOn
  have hu (z : ℂ) : ‖z-w‖ * ‖q z‖ ≤ max C 0 := by
    by_cases h : q z = 0
    · simp [h]
    exact (le_abs_self _).trans ((hC z (subset_tsupport q h)).trans (le_max_left _ _))
  have ha : Integrable (fun z ↦ (1+‖z-w‖)*‖q z‖) volume :=
    (show Continuous (fun z ↦ (1+‖z-w‖)*‖q z‖) by fun_prop).integrable_of_hasCompactSupport
      (hc.norm.mul_left)
  have ht := translated_product_integrable hcont
    (show Measurable unitPole from Measurable.indicator (by fun_prop) measurableSet_closedBall)
    hb (h := fun s ↦ ‖1 / (γ s-w)‖) (by fun_prop) hi.norm
  apply Integrable.mono' ((ha.mul_prod hi.norm).add (ht.const_mul (max C 0)))
    (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with p
  simp only [Pi.add_apply,← mul_assoc]
  exact ray_test_bound (γ p.2) _ w _ (fun e ↦ hw ⟨p.2,e⟩) (hu p.1)

end HeunSpectralTrees.Selection
