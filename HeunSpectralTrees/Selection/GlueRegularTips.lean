module

public import HeunSpectralTrees.Selection.GlueRotation

@[expose] public section

/-! # The polynomial of a cyclic orbit of distinct tips -/

noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry HeunSpectralTrees.Finite.Model
open scoped Real ComplexConjugate Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z w : ℂ} {i : Bool} {s L : ℝ}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ}

open HeunSpectralTrees.Finite

variable {X Y : Fin (k+1) → ℂ} {γ δ : Fin (k+1) → ℝ → ℂ}
    {j l : Fin (k+1)}

open HeunSpectralTrees.LowRadial HeunSpectralTrees.LowContact.Motion

variable {d : Cycle γ}

theorem phase_step_pow (k : ℕ) : phase (step k) ^ (k+1) = 1 := by
  rw [← phase_nat_mul,Nat.cast_add,Nat.cast_one,show ((k:ℝ)+1)*step k = 2*π by
    unfold step;field_simp,phase]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem regular_polynomial (hi : Function.Injective X)
    (ht : ∀ j, X j = phase (j.val * step k) * X 0) :
    rootPolynomial X = Polynomial.X^(k+1) - C (X 0 ^ (k+1)) := by
  have hh : ∀ j, X j ^ (k+1) = X 0 ^ (k+1) := by
    intro j
    rw [ht j,mul_pow,phase_nat_mul,← pow_mul,mul_comm j.val,pow_mul,
      phase_step_pow,one_pow,one_mul]
  let P := Polynomial.X^(k+1) - rootPolynomial X
  have hd := natDegree_rootPolynomial X
  have hq := (monic_rootPolynomial X).coeff_natDegree
  rw [hd] at hq
  have hp : P.natDegree < k+1 := by
    apply lt_of_le_of_ne
    · exact (natDegree_sub_le _ _).trans (by rw [hd,natDegree_X_pow,max_self])
    intro he
    have hne : P ≠ 0 := fun e ↦ by simp [e] at he
    have hn : P.coeff P.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne
    rw [he] at hn
    exact hn (by unfold P; rw [coeff_sub,hq,coeff_X_pow_self,sub_self])
  have he : P = C (X 0 ^ (k+1)) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi
    · intro j
      have hv : (rootPolynomial X).eval (X j) = 0 := by
        rw [eval_rootPolynomial]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      unfold P
      rw [eval_sub,eval_pow,eval_X,hv,sub_zero,hh,eval_C]
    rw [Fintype.card_fin,natDegree_C]
    exact max_lt hp (Nat.succ_pos k)
  unfold P at he
  linear_combination -he

end HeunSpectralTrees.Selection
