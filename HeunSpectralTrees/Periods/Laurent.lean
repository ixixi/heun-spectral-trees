module

public import HeunSpectralTrees.Periods.Operator
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Leading Laurent terms at infinity

The local coordinate is x = 1/t. The leading term is allowed to have
any integral order and the analytic factor is allowed to vanish.
-/

@[expose] public section
noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter
open scoped Topology

theorem reciprocal_derivative {g a : ℂ → ℂ} {m : ℤ}
    (ha : AnalyticAt ℂ a 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x⁻¹ = x ^ m * a x) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), deriv g x⁻¹ =
      x ^ (m + 1) * (-(m : ℂ) * a x - x * deriv a x) := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx he' ha'
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hx)] at he'
  change x ≠ 0 at hx
  have hd := ((hasDerivAt_zpow m x (.inl hx)).fun_mul
    ha'.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (show (fun z => g z⁻¹) =ᶠ[𝓝 x] _ from he')
  have h := hd.comp_of_eq x⁻¹ (hasDerivAt_inv (inv_ne_zero hx)) (inv_inv x).symm
  simp only [Function.comp_def, inv_inv] at h
  rw [h.deriv, zpow_sub₀ hx, zpow_add₀ hx, zpow_one]
  field_simp
  ring

theorem reciprocal_jet {g a : ℂ → ℂ} {m : ℤ}
    (ha : AnalyticAt ℂ a 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), g x⁻¹ = x ^ m * a x) (r : ℕ) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      b 0 = (-1 : ℂ) ^ r * rising m r * a 0 ∧
      ∀ᶠ x in 𝓝[≠] (0 : ℂ), iteratedDeriv r g x⁻¹ = x ^ (m + (r : ℤ)) * b x := by
  induction r with
  | zero => exact ⟨a, ha, by simp, by simpa using he⟩
  | succ r ih =>
    obtain ⟨b, hb, hb0, he'⟩ := ih
    let c := (m + (r : ℤ))
    refine ⟨fun x => -(c : ℂ) * b x - x * deriv b x, ?_, ?_, ?_⟩
    · exact (analyticAt_const.mul hb).sub (analyticAt_id.mul hb.deriv)
    · dsimp only
      rw [hb0, rising_succ, pow_succ]
      simp only [c, Int.cast_add, Int.cast_natCast]
      ring
    · rw [iteratedDeriv_succ]
      simpa only [Nat.cast_succ, ← add_assoc, c] using reciprocal_derivative hb he'

theorem degree_derivative_iterate (Q : ℂ[X]) (j : ℕ) :
    (derivative^[j] Q).natDegree = Q.natDegree - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

theorem leading_derivative_iterate {k j : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree = k + 1)
    (hm : Q.Monic) (hj : j ≤ k + 1) :
    (derivative^[j] Q).reverse.eval 0 = ((k + 1).descFactorial j : ℂ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, ← coeff_natDegree, degree_derivative_iterate,
    coeff_iterate_derivative, hQ, Nat.sub_add_cancel hj, ← hQ, coeff_natDegree, hm.leadingCoeff,
    nsmul_eq_mul, mul_one]

/-- The limiting coefficient of the rth scaled derivative, with r = k - j. -/
theorem leading_pf_coefficient {k j : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree = k + 1)
    (hm : Q.Monic) (hj : j ≤ k) :
    ((k : ℂ) + 1 - j) / ((j.factorial : ℂ) * rising (alpha k) (k - j)) *
      (derivative^[j] Q).reverse.eval 0 =
    ((k : ℂ) + 1) * (k.choose (k - j) : ℂ) / rising (alpha k) (k - j) := by
  have h := Nat.add_one_mul_choose_eq k (k - j)
  rw [← show k + 1 - j = k - j + 1 by omega,
    Nat.choose_symm (show j ≤ k + 1 by omega)] at h
  have he : ((k : ℂ) + 1) * (k.choose (k - j) : ℂ) =
      ((k + 1).choose j : ℂ) * (k + 1 - (j : ℂ)) := by
    rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, ← Nat.cast_sub (show j ≤ k + 1 by omega)]
    exact_mod_cast h
  rw [leading_derivative_iterate hQ hm (by omega : j ≤ k + 1),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, he]
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp

end HeunSpectralTrees.Periods

