module

public import HeunSpectralTrees.Main.Recovery
public import HeunSpectralTrees.Band.Beta
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # The finite beta calculation for the exterior moments -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k : ℕ} (A : Operator k)

theorem symbol_binomial (m : ℕ) (x : ℝ) :
    (A.symbol x ^ m).coeff 0 =
      ∑ j ∈ Finset.range (m+1),
        ((m.choose j : ℂ) * (-1:ℂ)^j * (((A.Q k).reverse - 1)^j).coeff m) *
          Complex.ofReal (x^(k*j) * (1-x^k)^(m-j)) := by
  let P := (A.Q k).reverse
  let t := (x:ℂ)^k
  have h : 1 - C t * P = C (-t) * (P-1) + C (1-t) := by
    rw [map_neg, map_sub, map_one]
    ring
  rw [moment_integrand, h, add_pow, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_C_mul]
  simp only [t, P, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one]
  rw [neg_pow, pow_mul]
  ring

theorem beta_expansion (m : ℕ) :
    A.moment m = ∑ j ∈ Finset.range (m+1),
      ((m.choose j : ℂ) * (-1:ℂ)^j * betaWeight k j (m-j)) *
        (((A.Q k).reverse - 1)^j).coeff m := by
  simp only [moment, symbol_binomial]
  rw [intervalIntegral.integral_finsetSum (fun _ _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, betaWeight]
  ring

def branchSeries : PowerSeries ℂ :=
  PowerSeries.subst (↑((A.Q k).reverse - 1) : PowerSeries ℂ)
    (PowerSeries.binomialSeries ℂ (-(k:ℂ)⁻¹))

theorem reciprocal_zero :
    PowerSeries.constantCoeff (↑((A.Q k).reverse - 1) : PowerSeries ℂ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe,
    coeff_sub, coeff_zero_reverse, A.monic.leadingCoeff, coeff_one_zero, sub_self]

theorem branchSeries_coeff (m : ℕ) :
    PowerSeries.coeff m A.branchSeries = ∑ j ∈ Finset.range (m+1),
      Ring.choose (-(k:ℂ)⁻¹) j * (((A.Q k).reverse - 1)^j).coeff m := by
  rw [branchSeries, PowerSeries.coeff_subst'
    (PowerSeries.HasSubst.of_constantCoeff_zero' A.reciprocal_zero),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m+1))]
  · simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      ← Polynomial.coe_pow, coeff_coe]
  · intro j hj
    by_contra h
    have hlt : m < j := by simp only [Finset.mem_coe, Finset.mem_range] at h; omega
    have hd := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr A.reciprocal_zero) j
    exact hj (by simp only [PowerSeries.X_pow_dvd_iff.mp hd m hlt, smul_zero])

theorem moment_formula_scaled (m : ℕ) :
    (ascPochhammer ℂ m).eval ((k:ℂ)⁻¹ + 1) * A.moment m =
      (m.factorial : ℂ) * PowerSeries.coeff m A.branchSeries := by
  rw [beta_expansion, branchSeries_coeff, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_assoc, beta_choose A.pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_assoc]

theorem moment_formula (m : ℕ) :
    A.moment m = (m.factorial : ℂ) / (ascPochhammer ℂ m).eval (1+(k:ℂ)⁻¹) *
      PowerSeries.coeff m A.branchSeries := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr A.pos
  have hp := ascPochhammer_pos m (1+(k:ℝ)⁻¹) (by positivity)
  have hn : (ascPochhammer ℂ m).eval (1+(k:ℂ)⁻¹) ≠ 0 := by
    have e (n : ℕ) (x : ℝ) : Complex.ofReal ((ascPochhammer ℝ n).eval x) =
        (ascPochhammer ℂ n).eval (x:ℂ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_eval, Complex.ofReal_mul, ih, ascPochhammer_succ_eval,
          Complex.ofReal_add, Complex.ofReal_natCast]
    simpa only [e, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_natCast] using Complex.ofReal_ne_zero.mpr hp.ne'
  rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, add_comm 1]
  exact A.moment_formula_scaled m

end HeunSpectralTrees.Operator
