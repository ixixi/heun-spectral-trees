module

public import HeunSpectralTrees.Main.MomentFormula
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Recovering the leading polynomial by a truncated inverse power -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k : ℕ} (A : Operator k)

theorem binomial_power (r : ℂ) (d : ℕ) :
    PowerSeries.binomialSeries ℂ r ^ d = PowerSeries.binomialSeries ℂ ((d:ℂ)*r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, PowerSeries.binomialSeries_add]

theorem normalized_root {P : ℂ[X]} (hk : 0 < k)
    (hP : PowerSeries.constantCoeff (↑(P - 1) : PowerSeries ℂ) = 0) :
    (PowerSeries.subst (↑(P - 1) : PowerSeries ℂ)
      (PowerSeries.binomialSeries ℂ (-(k:ℂ)⁻¹)) : PowerSeries ℂ)^k *
      (↑P : PowerSeries ℂ) = 1 := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : PowerSeries.binomialSeries ℂ (1:ℂ) = 1 + PowerSeries.X := by
    simpa only [Nat.cast_one, pow_one] using
      (PowerSeries.binomialSeries_nat (R := ℂ) (A := ℂ) 1)
  have h : PowerSeries.binomialSeries ℂ (-(k:ℂ)⁻¹)^k * (1+PowerSeries.X) = 1 := by
    rw [binomial_power, mul_neg, mul_inv_cancel₀ hn, ← h1, ← PowerSeries.binomialSeries_add,
      neg_add_cancel, PowerSeries.binomialSeries_zero]
  have ha := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  have e := congrArg (PowerSeries.substAlgHom (R := ℂ) ha) h
  rw [map_mul, map_pow, map_add, map_one, PowerSeries.substAlgHom_X] at e
  change _ * (1 + (↑(P - 1) : PowerSeries ℂ)) = (1:PowerSeries ℂ) at e
  have ep : 1 + (↑(P - 1) : PowerSeries ℂ) = ↑P := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, add_sub_cancel]
  rw [ep, PowerSeries.coe_substAlgHom] at e
  exact e

theorem branchSeries_power :
    A.branchSeries ^ k * (↑(A.Q k).reverse : PowerSeries ℂ) = 1 :=
  normalized_root A.pos A.reciprocal_zero

theorem branchSeries_constant :
    PowerSeries.constantCoeff A.branchSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, branchSeries_coeff]
  simp

/-- The coefficients use only the first k+2 terms in the exterior expansion. -/
def momentPolynomial {k : ℕ} (data : ℕ → ℂ) : ℂ[X] :=
  ∑ m ∈ Finset.range (k+2), monomial m
    ((ascPochhammer ℂ m).eval ((k:ℂ)⁻¹+1) / (m.factorial:ℂ) * data m)

theorem momentPolynomial_eq :
    momentPolynomial (k := k) A.moment = PowerSeries.trunc (k+2) A.branchSeries := by
  rw [momentPolynomial, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [div_mul_eq_mul_div, moment_formula_scaled, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

theorem inverse_truncation {f g : PowerSeries ℂ} {d n : ℕ}
    (hf : PowerSeries.constantCoeff f = 1) (h : f^d * g = 1) :
    PowerSeries.trunc (n+1) (((↑(PowerSeries.trunc (n+1) f) : PowerSeries ℂ)^d)⁻¹) =
      PowerSeries.trunc (n+1) g := by
  let t : PowerSeries ℂ := (↑(PowerSeries.trunc (n+1) f) : PowerSeries ℂ)^d
  have hc : PowerSeries.constantCoeff t ≠ 0 := by
    unfold t
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left (Nat.zero_lt_succ _),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, one_pow]
    exact one_ne_zero
  have e : PowerSeries.trunc (n+1) t = PowerSeries.trunc (n+1) (f^d) :=
    PowerSeries.trunc_trunc_pow f _ _
  have ht : PowerSeries.trunc (n+1) (t*g) = PowerSeries.trunc (n+1) (1:PowerSeries ℂ) := by
    rw [← PowerSeries.trunc_trunc_mul, e, PowerSeries.trunc_trunc_mul, h]
  change PowerSeries.trunc (n+1) t⁻¹ = _
  calc
    _ = PowerSeries.trunc (n+1) (t⁻¹ * (1:PowerSeries ℂ)) := by rw [mul_one]
    _ = PowerSeries.trunc (n+1) (t⁻¹ * (t*g)) := by
      rw [← PowerSeries.trunc_mul_trunc, ← ht, PowerSeries.trunc_mul_trunc]
    _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel t hc, one_mul]

def recoverPolynomial (k : ℕ) (data : ℕ → ℂ) : ℂ[X] :=
  reflect (k+1) (PowerSeries.trunc (k+2)
    (((↑(momentPolynomial (k := k) data) : PowerSeries ℂ)^k)⁻¹))

theorem recoverPolynomial_moments :
    recoverPolynomial k A.moment = A.Q k := by
  have hd : (A.Q k).reverse.natDegree < k+2 := by
    rw [reverse, A.degree_top]
    exact Nat.lt_succ_of_le (natDegree_reflect_le.trans (max_le le_rfl A.degree_top.le))
  rw [recoverPolynomial, momentPolynomial_eq,
    inverse_truncation A.branchSeries_constant A.branchSeries_power,
    PowerSeries.trunc_coe_eq_self hd, reverse, A.degree_top, reflect_reflect]

end HeunSpectralTrees.Operator
