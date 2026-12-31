module

public import HeunSpectralTrees.Band.Moments
public import HeunSpectralTrees.Band.Laurent
import Mathlib.Algebra.Ring.GeomSum

/-! # Recovering the leading polynomial from the first spectral moments -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial

variable {k m : ℕ} (A B : Operator k)

/-- The reciprocal polynomial enters the original symbol with a single shift. -/
theorem moment_integrand (x : ℝ) (m : ℕ) :
    (A.symbol x ^ m).coeff 0 =
      ((1 - C ((x : ℂ)^k) * (A.Q k).reverse)^m).coeff m := by
  let p : ℂ[X] := 1 - C ((x : ℂ)^k) * (A.Q k).reverse
  have h : A.symbol x = p.toLaurent * LaurentPolynomial.T (-1) := by
    simp only [p, A.symbol_reverse, map_sub, map_one, map_mul, toLaurent_C]
  rw [h, mul_pow, LaurentPolynomial.T_pow, ← map_pow, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_mul_single_apply, mul_one, signed_toLaurent,
    show (0 : ℤ) + -((m : ℤ)* -1) = m by omega, coeffZ_natCast]

theorem first_difference_mul {p : ℂ[X]} (q : ℂ[X]) (h : ∀ i < m, p.coeff i = 0) :
    (p*q).coeff m = p.coeff m * q.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (m,0)]
  · rintro ⟨i,j⟩ hij hne
    have he : i+j=m := Finset.mem_antidiagonal.mp hij
    have hi : i < m := by
      by_contra! hn
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    rw [h i hi, zero_mul]
  · simp

theorem power_difference_coeff {p q : ℂ[X]} (hm : 0 < m)
    (h : ∀ i < m, p.coeff i = q.coeff i) :
    (p^m).coeff m - (q^m).coeff m =
      (p.coeff m - q.coeff m) * (m * (p.coeff 0)^(m-1)) := by
  rw [← coeff_sub, ← (Commute.all p q).mul_geom_sum₂ m,
    first_difference_mul _ (fun i hi => by rw [coeff_sub, h i hi, sub_self]),
    coeff_sub, finsetSum_coeff]
  have hs (i : ℕ) (hi : i ∈ Finset.range m) :
      (p^i * q^(m-1-i)).coeff 0 = (p.coeff 0)^(m-1) := by
    have hi' := Finset.mem_range.mp hi
    simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow]
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, ← h 0 hm, ← pow_add,
      show i+(m-1-i) = m-1 by omega]
  rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

def recoveryWeight (k m : ℕ) (x : ℝ) := (m : ℝ) * x^k * (1-x^k)^(m-1)

theorem recoveryWeight_integral_pos (hk : 0 < k) (hm : 0 < m) :
    0 < ∫ x in (0 : ℝ)..1, recoveryWeight k m x := by
  have hc : Continuous (recoveryWeight k m) :=
    (continuous_const.mul (continuous_id.pow _)).mul
      ((continuous_const.sub (continuous_id.pow _)).pow _)
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun x hx => ?_) zero_lt_one
  have hh := sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 hk.ne')
  have hp := hx.1
  unfold recoveryWeight
  positivity

theorem spectral_difference (hm : 0 < m)
    (h : ∀ i < m, (A.Q k).reverse.coeff i = (B.Q k).reverse.coeff i) :
    A.moment m - B.moment m =
      ((B.Q k).reverse.coeff m - (A.Q k).reverse.coeff m) *
        Complex.ofReal (∫ x in (0 : ℝ)..1, recoveryWeight k m x) := by
  have hc (D : Operator k) := D.continuous_symbol_pow_coeff m 0
  simp only [neg_zero] at hc
  rw [moment, moment, ← intervalIntegral.integral_sub ((hc A).intervalIntegrable _ _)
    ((hc B).intervalIntegrable _ _), ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [moment_integrand, moment_integrand, power_difference_coeff hm]
  · simp only [recoveryWeight, coeff_sub, coeff_C_mul, coeff_one_zero, coeff_zero_reverse,
      A.monic.leadingCoeff, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · intro i hi
    rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, h i hi]

theorem recovery (h : ∀ m, 1 ≤ m → m ≤ k+1 → A.moment m = B.moment m) :
    A.Q k = B.Q k := by
  have hr (m : ℕ) (hm : m ≤ k+1) :
      (A.Q k).reverse.coeff m = (B.Q k).reverse.coeff m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m.eq_zero_or_pos with he|hp
      · rw [he, coeff_zero_reverse, coeff_zero_reverse, A.monic.leadingCoeff, B.monic.leadingCoeff]
      have hd := A.spectral_difference B hp (fun i hi => ih i hi (hi.le.trans hm))
      rw [h m hp hm, sub_self, eq_comm, mul_eq_zero] at hd
      have hpos := recoveryWeight_integral_pos A.pos hp
      exact (sub_eq_zero.mp (hd.resolve_right (Complex.ofReal_ne_zero.mpr hpos.ne'))).symm
  ext i
  rcases le_or_gt i (k+1) with hi|hi
  · have he := hr (k+1-i) (Nat.sub_le _ _)
    rw [coeff_reverse, coeff_reverse, A.degree_top, B.degree_top,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi] at he
    exact he
  rw [coeff_eq_zero_of_natDegree_lt (A.degree_top.trans_lt hi),
    coeff_eq_zero_of_natDegree_lt (B.degree_top.trans_lt hi)]

end HeunSpectralTrees.Operator
