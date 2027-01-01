module

public import HeunSpectralTrees.LowRadial.Eta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # Exponential estimates outside a bounded interval -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low MeasureTheory
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {x A : ℝ}

theorem width (Q : Fin (k+1) → ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ j, |(Q j).re| ≤ A := by
  refine ⟨∑ j, |(Q j).re|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro j
  exact Finset.single_le_sum (f := fun l => |(Q l).re|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

theorem eta_norm (Q : Fin (k+1) → ℂ) (m : Fin (k+1)) (x y : ℝ) :
    ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ = Real.exp (x/k) *
      ∏ j, ‖1-exp ((x:ℂ)+(y:ℂ)*I-Q j)‖ ^ (-((k:ℝ)⁻¹)) := by
  have h (n : ℤ) : ‖phase k n‖ = 1 := norm_exp_ofReal_mul_I _
  rw [eta,norm_mul,norm_mul,h,one_mul,norm_exp,norm_prod]
  simp_rw [factor_norm]
  rw [show (k:ℂ) = ↑(k:ℝ) by simp,div_ofReal_re]
  simp

theorem outside_left {u : ℂ} (hu : u.re ≤ -1) : (1:ℝ)/2 ≤ ‖1-exp u‖ := by
  have h : ‖exp u‖ ≤ (1:ℝ)/2 := by
    rw [norm_exp]
    refine (Real.exp_le_exp.mpr hu).trans ?_
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have he := norm_sub_norm_le (1:ℂ) (exp u)
  rw [norm_one] at he
  linarith

theorem outside_right {u : ℂ} (ha : 1 ≤ u.re) (ht : x ≤ u.re) :
    Real.exp (x-1) ≤ ‖1-exp u‖ := by
  have he := norm_sub_norm_le (exp u) (1:ℂ)
  rw [norm_one,norm_exp,norm_sub_rev] at he
  have hl : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hu : 2 ≤ Real.exp u.re := hl.trans (Real.exp_le_exp.mpr ha)
  have h : Real.exp (x-1) ≤ Real.exp u.re/2 := by
    rw [Real.exp_sub]
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hl)
  linarith

def leftConst (k : ℕ) := (((1:ℝ)/2)^(-((k:ℝ)⁻¹))) ^ (k+1)

def topConst (k : ℕ) (A : ℝ) := Real.exp (((k:ℝ)+1)*(A+1)/k)

theorem eta_left (hA : ∀ j, |(Q j).re| ≤ A) (m : Fin (k+1)) (y : ℝ) (hx : x ≤ -(A+1)) :
    ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ Real.exp ((k:ℝ)⁻¹*x) * leftConst k := by
  rw [eta_norm,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j : Fin (k+1), ((1:ℝ)/2)^(-((k:ℝ)⁻¹)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro j _
      apply Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1:ℝ)/2) _ (by simp)
      apply outside_left
      simp only [sub_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
      linarith [(abs_le.mp (hA j)).1]
    _ = _ := by simp [leftConst]

theorem eta_right (hk : 1 < k) (hA : ∀ j, |(Q j).re| ≤ A)
    (m : Fin (k+1)) (y : ℝ) (hx : A+1 ≤ x) :
    ‖eta Q m ((x:ℂ)+(y:ℂ)*I)‖ ≤ topConst k A * Real.exp (-x) := by
  rw [eta_norm]
  calc
    _ ≤ Real.exp (x/k) * ∏ _j : Fin (k+1), Real.exp (x-A-1)^(-((k:ℝ)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro j _
      apply Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) _ (by simp)
      apply outside_right <;>
        simp only [sub_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero] <;>
        linarith [(abs_le.mp (hA j)).2]
    _ = _ := by
      have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_nat_mul,
        topConst,← Real.exp_add,← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring

end
end HeunSpectralTrees.LowRadial
