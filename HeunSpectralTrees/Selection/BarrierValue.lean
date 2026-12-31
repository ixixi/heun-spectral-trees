module

public import HeunSpectralTrees.Selection.BarrierProduct
public import HeunSpectralTrees.Selection.BarrierLower
public import HeunSpectralTrees.Selection.RankHeight
public import HeunSpectralTrees.Geometry.MovingHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A scale-invariant objective extending by zero to the divisor
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ} {b : ℂ}

def barrierValue (X : Fin (k+1) → ℂ) : ℝ :=
  ‖weightedRoots X‖ * Real.exp (-((barrierDegree k + 1 : ℕ):ℝ) * metricHeight k (rootPolynomial X) 0)

theorem regular_multiplicity (hk : 2 ≤ k) (hi : Function.Injective X) (z : ℂ) :
    (rootPolynomial X).rootMultiplicity z < k := by
  rw [multiplicity_rootPolynomial]
  have h : (Finset.univ.filter fun i ↦ z = X i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi' j hj'
    exact hi ((Finset.mem_filter.mp hi').2.symm.trans (Finset.mem_filter.mp hj').2)
  exact lt_of_le_of_lt h hk

theorem divisor_nonroot (h : divisorProduct X ≠ 0) :
    (rootPolynomial X).eval 0 ≠ 0 := by
  rw [eval_rootPolynomial,Finset.prod_ne_zero_iff]
  intro i _
  rw [zero_sub]
  exact neg_ne_zero.mpr ((divisor_ne_zero.mp h).1 i)

theorem barrier_positive : 0 < barrierValue X ↔ divisorProduct X ≠ 0 := by
  rw [barrierValue,mul_pos_iff_of_pos_right (Real.exp_pos _),norm_pos_iff,weightedRoots_ne_zero]

theorem barrier_zero (h : divisorProduct X = 0) : barrierValue X = 0 := by
  simp [barrierValue,weightedRoots,h]

theorem barrier_scaling (hk : 2 ≤ k) (hb : b ≠ 0) (X : Fin (k+1) → ℂ) :
    barrierValue (b • X) = barrierValue X := by
  by_cases h : divisorProduct X = 0
  · rw [barrier_zero h,barrier_zero (by rw [divisor_homogeneous,h,mul_zero])]
  have hm := regular_multiplicity hk (divisor_ne_zero.mp h).2
  have he := similar_height (p := (X,0)) (by omega) hm hb 0
  have hs : similar 0 b (X,(0:ℂ)) = (b • X,0) := by
    apply Prod.ext
    · funext j
      simp [similar]
    · simp [similar]
  rw [hs] at he
  change metricHeight k (rootPolynomial (b • X)) 0 = _ at he
  rw [barrierValue,barrierValue,weightedRoots_homogeneous,norm_smul,norm_pow,he,mul_add,
    Real.exp_add,neg_mul ((barrierDegree k + 1 : ℕ):ℝ) (Real.log ‖b‖),Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log (norm_pos_iff.mpr hb)]
  have hn := norm_ne_zero_iff.mpr hb
  field_simp

theorem sphere_root (h : ‖X‖ = 1) : (∀ j, ‖X j‖ ≤ 1) ∧ (∃ j, ‖X j‖ = 1) := by
  have hb (j) := (norm_le_pi_norm X j).trans_eq h
  refine ⟨hb,?_⟩
  by_contra! hn
  exact h.not_lt ((pi_norm_lt_iff zero_lt_one).mpr fun j ↦ (hb j).lt_of_ne (hn j))

theorem barrier_bound (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ Y : Fin (k+1) → ℂ, ‖Y‖ = 1 → barrierValue Y ≤ ‖weightedRoots Y‖ * C := by
  obtain ⟨c,hc⟩ := normalized_height_lower (k := k) (by omega)
  refine ⟨Real.exp (-((barrierDegree k+1:ℕ):ℝ)*c),?_⟩
  intro Y hY
  by_cases h : divisorProduct Y = 0
  · rw [barrier_zero h]
    positivity
  obtain ⟨hb,hj⟩ := sphere_root hY
  have hm := regular_multiplicity hk (divisor_ne_zero.mp h).2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (hc Y hm hb hj) (by exact neg_nonpos.mpr (Nat.cast_nonneg _))))
    (norm_nonneg _)

end HeunSpectralTrees.Selection
