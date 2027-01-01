module

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import HeunSpectralTrees.Finite.HighHalf
public import HeunSpectralTrees.Finite.HighLength

@[expose] public section

/-! # The Schwarz–Christoffel differential in logarithmic coordinates -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

variable {k : ℕ} {r : ℝ} {z : ℂ}

def core (k : ℕ) (z : ℂ) := 1+exp (k*z)

def D (k : ℕ) (r : ℝ) (z : ℂ) := (r:ℂ)*exp (z-log (core k z)/k)

def U (k : ℕ) (r : ℝ) (z : ℂ) :=
  ∫ t in Iic z.re, D k r (t+z.im*I)

theorem D_real (k : ℕ) (r t : ℝ) : D k r t = speed k r t := by
  have hp : 0 ≤ 1+Real.exp (k*t) := by positivity
  rw [D, speed, potential, ofReal_mul, ofReal_exp, ofReal_sub, ofReal_div,
    ofReal_natCast, ofReal_log hp]
  simp [core]

theorem U_real (k : ℕ) (r t : ℝ) : U k r t = arclength k r t := by
  simp only [U,arclength,ofReal_re,ofReal_im,ofReal_zero,zero_mul,add_zero,D_real,
    integral_complex_ofReal]

theorem D_ne (k : ℕ) (hr : 0 < r) (z : ℂ) : D k r z ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)

theorem core_im (k : ℕ) (z : ℂ) :
    (core k z).im = Real.exp (k*z.re)*Real.sin (k*z.im) := by
  simp [core,exp_im,mul_re,mul_im]

theorem core_nonnegative (hk : 0 < k) (hz : z ∈ enclosed k) :
    0 ≤ (core k z).im := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  rw [core_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg h.le hz.1) ((le_div_iff₀' h).mp hz.2))

theorem core_interior (hk : 0 < k) (hz : z ∈ slit k) : core k z ∈ slitPlane := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  refine Or.inr ?_
  rw [core_im]
  exact (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos h hz.1) ((lt_div_iff₀' h).mp hz.2))).ne'

theorem D_regular (hk : 0 < k) (hz : z ∈ slit k) : DifferentiableAt ℂ (D k r) z := by
  have hh : DifferentiableAt ℂ (core k) z := by unfold core; fun_prop
  exact differentiableAt_const _ |>.mul ((differentiableAt_id.sub
    ((hh.clog (core_interior hk hz)).div_const (k:ℂ))).cexp)

theorem core_left (hk : 0 < k) (hx : z.re < 0) : 0 < (core k z).re := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have he : ‖exp (k*z)‖ < 1 := by simpa [norm_exp,mul_re] using
    (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg h hx))
  have ha := (abs_lt.mp ((abs_re_le_norm _).trans_lt he)).1
  simpa [core,add_comm] using neg_lt_iff_pos_add.mp ha

theorem log_right (hk : 0 < k) (hz : z ∈ enclosed k) (hx : 0 < z.re) :
    log (core k z) = k*z+log (core k (-z)) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h₁ := core_left (z := -z) hk (by simpa)
  have hi : (core k (-z)).im ≤ 0 := by
    rw [core_im,neg_im,mul_neg,Real.sin_neg,mul_neg]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg h.le hz.1)
        ((le_div_iff₀' h).mp hz.2)))
  have ha : arg (core k (-z)) ≤ 0 := by
    rcases hi.eq_or_lt with he | he
    · exact (arg_eq_zero_iff.mpr ⟨h₁.le,he⟩).le
    exact (arg_neg_iff.mpr he).le
  have hw : core k (-z) ≠ 0 := slitPlane_ne_zero (Or.inl h₁)
  have he : exp (k*z+log (core k (-z))) = core k z := by
    rw [exp_add,exp_log hw,core,core,mul_neg,exp_neg,mul_add,mul_one,
      mul_inv_cancel₀ (exp_ne_zero _),add_comm]
  rw [← he,log_exp]
  · simp only [add_im,mul_im,natCast_re,natCast_im,zero_mul,add_zero,log_im]
    exact (neg_pi_lt_arg _).trans_le (le_add_of_nonneg_left (mul_nonneg h.le hz.1))
  · simp only [add_im,mul_im,natCast_re,natCast_im,zero_mul,add_zero,log_im]
    exact (add_le_of_nonpos_right ha).trans ((le_div_iff₀' h).mp hz.2)

theorem D_right (hk : 0 < k) (hz : z ∈ enclosed k) (hx : 0 < z.re) :
    D k r z = (r:ℂ)*exp (-(log (core k (-z))/k)) := by
  rw [D,log_right hk hz hx,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)]
  ring_nf

end
end HeunSpectralTrees.Finite.High.Strip
