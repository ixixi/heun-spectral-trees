module

public import HeunSpectralTrees.Main.Product
public import HeunSpectralTrees.Periods.BetaLaw
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The moment series for the symmetric leading polynomial -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real

variable {k : ℕ} (A : Operator k)

theorem star_reverse (hQ : A.Q k = X^(k+1)-X) :
    (A.Q k).reverse - 1 = -(X^k) := by
  have h : reflect (k+1) (X:ℂ[X]) = X^k := by
    simpa only [pow_one,revAt_le (Nat.le_add_left 1 k),Nat.add_sub_cancel] using
      (reflect_monomial (k+1) 1 (R := ℂ))
  rw [reverse,A.degree_top,hQ,reflect_sub,reflect_monomial,h,revAt_le le_rfl,
    tsub_self,pow_zero]
  abel

theorem star_factor (hQ : A.Q k = X^(k+1)-X) (m j : ℕ) :
    (((A.Q k).reverse-1)^j).coeff m = if k*j = m then (-1:ℂ)^j else 0 := by
  rw [star_reverse A hQ,← neg_one_mul,← C_1,mul_pow,← pow_mul,← map_neg,
    ← map_pow,coeff_C_mul,coeff_X_pow]
  split_ifs <;> simp_all

theorem star_moment_zero (hQ : A.Q k = X^(k+1)-X) {m : ℕ} (hm : ¬ k ∣ m) :
    A.moment m = 0 := by
  rw [A.moment_formula,A.branchSeries_coeff]
  have h (j : ℕ) : k*j ≠ m := fun he => hm ⟨j,he.symm⟩
  simp [star_factor A hQ,h]

theorem star_moment (hQ : A.Q k = X^(k+1)-X) (j : ℕ) :
    A.moment (k*j) =
      ((k*j).factorial : ℂ) / (ascPochhammer ℂ (k*j)).eval (1+(k:ℂ)⁻¹) *
      ((ascPochhammer ℂ j).eval (k:ℂ)⁻¹ / j.factorial) := by
  have hk := A.pos
  have h : j ∈ Finset.range (k*j+1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hk))
  rw [A.moment_formula,A.branchSeries_coeff,Finset.sum_eq_single_of_mem j h]
  · rw [star_factor A hQ,ite_eq_left rfl]
    congr 1
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mpr
    rw [mul_right_comm,Operator.choose_neg_factorial,mul_right_comm,← mul_pow,neg_mul_neg,
      one_mul,one_pow,one_mul]
  · intro i _ hi
    have hn : k*i ≠ k*j := fun e => hi (Nat.eq_of_mul_eq_mul_left hk e)
    rw [star_factor A hQ,ite_eq_right hn,mul_zero]

theorem beta_power (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    (∫ x : ℝ, (x:ℂ)^j ∂betaMeasure a b) =
      (ascPochhammer ℂ j).eval (a:ℂ) / (ascPochhammer ℂ j).eval ((a+b:ℝ):ℂ) := by
  simpa using beta_mixed_moment ha hb j 0

theorem star_beta_product (hQ : A.Q k = X^(k+1)-X) (hk : 2 ≤ k) (j : ℕ) :
    A.moment (k*j) =
      (∫ x : ℝ, (x:ℂ)^(k*j) ∂betaMeasure 1 (k:ℝ)⁻¹) *
      ∫ y : ℝ, (y:ℂ)^j ∂betaMeasure (k:ℝ)⁻¹ (1-(k:ℝ)⁻¹) := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from hk)
  have ha : 0 < (k:ℝ)⁻¹ := by positivity
  have hb : 0 < 1-(k:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hk')
  rw [star_moment A hQ,beta_power _ _ zero_lt_one ha,beta_power _ _ ha hb,
    add_sub_cancel, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_one,ascPochhammer_eval_one,ascPochhammer_eval_one]

end HeunSpectralTrees.Periods
