module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed moments for the beta splitting variables -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real ENNReal

variable {a b : ℝ}

theorem betaPDF_measurable (a b : ℝ) : Measurable (betaPDF a b) :=
  (measurable_betaPDFReal a b).ennreal_ofReal

theorem betaPDF_toReal (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (betaPDF a b x).toReal = betaPDFReal a b x := by
  apply ENNReal.toReal_ofReal
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal,hx]

theorem betaPDF_integral (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℂ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, (betaPDFReal a b x : ℂ) * f x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (betaPDF_measurable a b)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [betaPDF_toReal ha hb, Complex.real_smul]

theorem betaPDF_shift (ha : 0 < a) (hb : 0 < b) (i j : ℕ) (x : ℝ) :
    betaPDFReal a b x * (x^i * (1-x)^j) =
    (beta (a+i) (b+j) / beta a b) * betaPDFReal (a+i) (b+j) x := by
  by_cases hx : 0 < x ∧ x < 1
  · have h := sub_pos.mpr hx.2
    have ha' : 0 < a+i := by positivity
    have hb' : 0 < b+j := by positivity
    have he : beta (a+i) (b+j) ≠ 0 := (beta_pos ha' hb').ne'
    simp only [betaPDFReal, ite_eq_left hx, show a+i-1 = a-1+i by ring,
      show b+j-1 = b-1+j by ring, Real.rpow_add hx.1, Real.rpow_add h, Real.rpow_natCast]
    field_simp
  · simp [betaPDFReal,hx]

theorem beta_mixed_ratio (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    (∫ x : ℝ, (x : ℂ)^i * (1-x : ℂ)^j ∂betaMeasure a b) =
      ((beta (a+i) (b+j) / beta a b : ℝ) : ℂ) := by
  have ha' : 0 < a+i := by positivity
  have hb' : 0 < b+j := by positivity
  have := isProbabilityMeasureBeta ha' hb'
  let c : ℂ := ↑(beta (a+i) (b+j) / beta a b)
  calc
    _ = ∫ _x, c ∂betaMeasure (a+i) (b+j) := by
      rw [betaPDF_integral ha hb, betaPDF_integral ha' hb']
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only [c]
      rw [mul_comm _ (Complex.ofReal (_ / _))]
      exact_mod_cast betaPDF_shift ha hb i j x
    _ = _ := by simp [c]

theorem pochhammer_gamma (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = ↑(Real.Gamma (a+n)) / ↑(Real.Gamma a) := by
  have h (m : ℕ) : (a : ℂ) ≠ -m := by
    intro e
    have h := congrArg Complex.re e
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← Complex.Gamma_add_nat_div_Gamma_eq _ h, ← Complex.ofReal_natCast n, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]

theorem pochhammer_ne (ha : 0 < a) (n : ℕ) : (ascPochhammer ℂ n).eval (a : ℂ) ≠ 0 := by
  rw [pochhammer_gamma ha]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne')
    (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne')

theorem beta_mixed_moment (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    (∫ x : ℝ, (x : ℂ)^i * (1-x : ℂ)^j ∂betaMeasure a b) =
      (ascPochhammer ℂ i).eval (a : ℂ) * (ascPochhammer ℂ j).eval (b : ℂ) /
      (ascPochhammer ℂ (i+j)).eval ((a+b : ℝ) : ℂ) := by
  rw [beta_mixed_ratio ha hb, pochhammer_gamma ha, pochhammer_gamma hb,
    pochhammer_gamma (add_pos ha hb), beta, beta, Nat.cast_add,
    show a+(i:ℝ)+(b+j) = a+b+(i+j) by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end HeunSpectralTrees.Periods
