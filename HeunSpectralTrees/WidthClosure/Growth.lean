module

public import HeunSpectralTrees.Selection.JointScale
public import HeunSpectralTrees.Selection.GlueTip
public import HeunSpectralTrees.Geometry.Rise
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Differential inequalities for a normalized minimizing seam -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection

variable {k : ℕ} {X : Fin (k+1) → ℂ} {γ : ℝ → ℂ} {s M D C : ℝ}

theorem regular (hk : 2 ≤ k) (h : X ∈ normalizedTies k) :
    ∀ z, (rootPolynomial X).rootMultiplicity z < k :=
  regular_multiplicity hk (divisor_ne_zero.mp h.1).2

theorem terminal_unit (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) : ‖terminalCoefficient γ‖ = 1 := by
  obtain ⟨δ,hδ,he⟩ := h.2.2
  have hd := natDegree_rootPolynomial X
  have hm := regular hk h
  have hQ := monic_rootPolynomial X
  have hk' : 0 < k := by omega
  rw [hr.terminal_norm hk' hd hQ hm,← hδ.terminal_norm hk' hd hQ hm,he,norm_one]

theorem speed_domination (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 < s) (j : Fin (k+1))
    (hc : 1 ≤ C) (hD : 0 ≤ D) (hj : ‖γ s - X j‖ ≤ C*‖γ s‖)
    (hd : ∀ i, i ≠ j → ‖γ s - X i‖ ≤ D) :
    ‖deriv γ s‖ ≤ C * D := by
  have hk' : 0 < k := by omega
  have hm := regular hk h
  have he := hr.arclength hk' (natDegree_rootPolynomial X) (monic_rootPolynomial X) hm hs
  have hp := norm_pos_iff.mpr (hr.regular hk' (natDegree_rootPolynomial X) hm hs).1
  rw [sub_zero,eval_rootPolynomial] at he
  have ht := congrArg norm he
  rw [norm_mul,norm_pow,norm_prod,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at ht
  have hu : (∏ i ∈ Finset.univ.erase j, ‖γ s-X i‖) ≤ D^k := by
    have ha := Finset.prod_le_prod₀ (s := Finset.univ.erase j)
      (fun i _ => norm_nonneg (γ s-X i)) (fun i hi => hd i (Finset.mem_erase.mp hi).1)
    simpa [Finset.prod_const,Finset.card_erase_of_mem] using ha
  have hj' := hj.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hc hk'.ne') hp.le)
  have hb := mul_le_mul hj' hu (by positivity) ((norm_nonneg _).trans hj')
  apply le_of_pow_le_pow_left₀ hk'.ne' (by positivity)
  apply le_of_mul_le_mul_left _ hp
  rw [ht,mul_pow,mul_left_comm,← mul_assoc (C^k)]
  exact hb

theorem speed_far (hk : 2 ≤ k) (h : X ∈ normalizedTies k)
    (hr : RayAt (X,(0:ℂ)) γ) (hs : 0 < s)
    (hm : ∀ i, ‖X i‖ ≤ M) (hM : 0 < M) (hs' : M ≤ ‖γ s‖) :
    ‖deriv γ s‖ ≤ ‖γ s‖+3*M := by
  have hp := hM.trans_le hs'
  have hd (i) : ‖γ s-X i‖ ≤ ‖γ s‖+M :=
    (norm_sub_le _ _).trans (add_le_add_right (hm i) _)
  refine (speed_domination hk h hr hs 0
    (C := (‖γ s‖+M)/‖γ s‖) (D := ‖γ s‖+M) (by rw [le_div_iff₀ hp];linarith)
    (by positivity) (by rw [div_mul_cancel₀ _ hp.ne'];exact hd _) (fun i _ => hd i)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hs' hM.le]

end HeunSpectralTrees.WidthClosure
