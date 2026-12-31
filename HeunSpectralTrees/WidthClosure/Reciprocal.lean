module

public import HeunSpectralTrees.WidthClosure.Multiplicity
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The reciprocal polynomial and the exceptional-label limit -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection Metric
open scoped Classical

variable {k : ℕ} {X Y : Fin (k+1) → ℂ} {z : ℂ} {j : Fin (k+1)}

def recipProd (X : Fin (k+1) → ℂ) (u : ℂ) := ∏ i, (1-u*X i)
def recipGrad (X : Fin (k+1) → ℂ) (u : ℂ) :=
  ∑ i, ∏ l ∈ Finset.univ.erase i, (1-u*X l)
def residual (X : Fin (k+1) → ℂ) (u : ℂ) :=
  1 + (k:ℂ)*recipProd X u - recipGrad X u

theorem recipProd_eq (X : Fin (k+1) → ℂ) (hz : z ≠ 0) :
    (rootPolynomial X).eval z = z^(k+1) * recipProd X z⁻¹ := by
  rw [eval_rootPolynomial,recipProd,← show (∏ _ : Fin (k+1), z) = z^(k+1) by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_sub,mul_one,mul_inv_cancel_left₀ hz]

theorem recipGrad_eq (X : Fin (k+1) → ℂ) (hz : z ≠ 0) :
    deriv (fun y => (rootPolynomial X).eval y) z = z^k * recipGrad X z⁻¹ := by
  rw [Polynomial.deriv,rootPolynomial,Polynomial.derivative_prod_finset,
    Polynomial.eval_finsetSum,recipGrad,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.derivative_X_sub_C,mul_one,Polynomial.eval_prod,
    ← show (∏ _ ∈ Finset.univ.erase i, z) = z^k by simp [Finset.card_erase_of_mem],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,mul_sub,mul_one,
    mul_inv_cancel_left₀ hz]

theorem exceptional_prod (hj : ∀ i, i ≠ j → Y i = 0) (u : ℂ) :
    recipProd Y u = 1-u*Y j := by
  unfold recipProd
  exact Finset.prod_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ hi => by simp [hj i hi])

theorem residual_zero (hj : ∀ i, i ≠ j → Y i = 0) (u : ℂ) : residual Y u = 0 := by
  have he : recipGrad Y u = 1+(k:ℂ)*recipProd Y u := by
    rw [recipGrad,← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · exact Finset.prod_eq_one fun i hi => by simp [hj i (Finset.mem_erase.mp hi).1]
    · rw [← show (∑ _ ∈ Finset.univ.erase j, recipProd Y u) =
          (k:ℂ)*recipProd Y u by simp [Finset.card_erase_of_mem]]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [recipProd,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        hj i (Finset.mem_erase.mp hi).1,mul_zero,sub_zero,one_mul]
  rw [residual,he,sub_self]

theorem continuous_prod (k : ℕ) :
    Continuous (fun p : (Fin (k+1) → ℂ) × ℂ => recipProd p.1 p.2) := by
  unfold recipProd
  fun_prop

theorem continuous_residual (k : ℕ) :
    Continuous (fun p : (Fin (k+1) → ℂ) × ℂ => residual p.1 p.2) := by
  unfold residual recipGrad recipProd
  fun_prop

end HeunSpectralTrees.WidthClosure
