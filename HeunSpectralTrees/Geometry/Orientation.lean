module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Orientation of periods and the seam difference -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open scoped ComplexConjugate Real

/-- The sign convention uses the derivatives, before complex conjugation
turns them into planar gradients. -/
def signedArea (x y z : ℂ) : ℝ := (conj (y - x) * (z - x)).im

theorem signedArea_cyclic (x y z : ℂ) :
    signedArea x y z = signedArea y z x := by
  simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem signedArea_conj (x y z : ℂ) :
    signedArea (conj x) (conj y) (conj z) = -signedArea x y z := by
  simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

theorem signedArea_scale (a x y z : ℂ) :
    signedArea (a * x) (a * y) (a * z) = Complex.normSq a * signedArea x y z := by
  rw [signedArea, ← mul_sub, ← mul_sub, signedArea, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem orientation_scale {a : ℂ} (ha : a ≠ 0) (x y z : ℂ) :
    signedArea (a * x) (a * y) (a * z) < 0 ↔ signedArea x y z < 0 := by
  rw [signedArea_scale]
  have h : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  constructor
  · intro hm
    exact lt_of_not_ge (fun hz => hm.not_ge (mul_nonneg h.le hz))
  · exact mul_neg_of_pos_of_neg h

theorem ratio_im (x y z : ℂ) :
    ((z - x) / (y - x)).im = signedArea x y z / Complex.normSq (y - x) := by
  rw [Complex.div_im, ← sub_div, signedArea, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem orientation_iff_ratio_im_neg {x y : ℂ} (h : y ≠ x) (z : ℂ) :
    signedArea x y z < 0 ↔ ((z - x) / (y - x)).im < 0 := by
  rw [ratio_im, div_lt_iff₀ (Complex.normSq_pos.mpr (sub_ne_zero.mpr h)), zero_mul]

/-- In a pair of half-sectors the outward axis has angles α and −α in the
two flat frames. The common horizontal integral cancels with opposite signs. -/
theorem seam_cancel {s t axis upper : ℂ} {α : ℝ}
    (hs : s = Complex.exp ((α : ℂ) * Complex.I) * axis + upper)
    (ht : t = Complex.exp ((-α : ℝ) * Complex.I) * axis + upper) :
    t - s = -2 * Complex.I * (Real.sin α : ℂ) * axis := by
  rw [hs, ht, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

/-- The same phase and orientation convention, including the last-to-first seam. -/
theorem seam_difference {k : ℕ} {S I : Fin (k + 1) → ℂ}
    (j : Fin (k + 1))
    (h : ∃ upper : ℂ,
      S j = Complex.exp (((π / k : ℝ) : ℂ) * Complex.I) * I j + upper ∧
      S (j + 1) = Complex.exp ((-(π / k) : ℝ) * Complex.I) * I j + upper) :
    S (j + 1) - S j = -2 * Complex.I * (Real.sin (π / k) : ℂ) * I j := by
  obtain ⟨_, hs, ht⟩ := h
  exact seam_cancel hs ht

/-- The apex exponent in each of the two integrals is above the integration threshold. -/
theorem apex_exponent (k : ℕ) : -1 < -(k : ℝ) / (k + 1 : ℝ) := by
  rw [lt_div_iff₀ (by positivity)]
  linarith

end HeunSpectralTrees.Geometry
