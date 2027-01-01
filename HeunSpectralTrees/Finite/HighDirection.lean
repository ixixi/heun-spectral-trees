module

public import HeunSpectralTrees.Finite.Orientation
public import HeunSpectralTrees.Finite.HighTarget
public import Mathlib.Analysis.Complex.Arg

@[expose] public section

/-! # Orientation from the simultaneous two-axis estimate

A projection perpendicular to either nominal direction controls every
weighted difference. The signs are fixed by choosing weights that cancel
the real part of the observed difference.
-/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate

noncomputable section

def weighted (p q : ℝ) (z w : ℂ) := (p:ℂ)*z-(q:ℂ)*w

theorem projection (z : ℂ) {a b : ℝ} (h : a^2+b^2 = 1) :
    a*z.re+b*z.im ≤ ‖z‖ := by
  have hz : z.re^2+z.im^2 = ‖z‖^2 := by linarith only [Complex.sq_norm_sub_sq_re z]
  have hsq : (a*z.re+b*z.im)^2 ≤ ‖z‖^2 := by
    rw [← hz,← one_mul (z.re^2+z.im^2),← h]
    nlinarith only [sq_nonneg (b*z.re-a*z.im)]
  nlinarith only [hsq,norm_nonneg z]

structure Pair where
  R : ℝ
  s : ℝ
  c : ℝ
  e : ℝ
  posR : 0 < R
  poss : 0 < s
  posc : 0 < c
  pose : 0 < e
  unit : s^2+c^2 = 1
  arc : 2*s ≤ 1

namespace Pair

variable (a : Pair)

def plus : ℂ := ⟨a.R*a.c,-(a.R*a.s)⟩
def minus : ℂ := ⟨a.R*a.c,a.R*a.s⟩
def goal := 2*a.R*a.s*a.c
def Close (z w : ℂ) : Prop := ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
  ‖weighted p q (z-a.plus) (w-a.minus)‖ < a.goal-a.e

theorem goal_le : a.goal ≤ a.R*a.c := by
  have h := mul_le_mul_of_nonneg_right a.arc (mul_pos a.posR a.posc).le
  unfold goal
  linarith only [h]

theorem modulus_plus : ‖a.plus‖ = a.R := by
  have h := Complex.sq_norm_sub_sq_re a.plus
  simp only [plus] at h
  have he : ‖a.plus‖^2 = a.R^2 := by
    unfold plus
    linarith only [h,congrArg (a.R^2 * ·) a.unit]
  exact (sq_eq_sq₀ (norm_nonneg _) a.posR.le).mp he

theorem modulus_minus : ‖a.minus‖ = a.R := by
  have h := Complex.sq_norm_sub_sq_re a.minus
  simp only [minus] at h
  have he : ‖a.minus‖^2 = a.R^2 := by
    unfold minus
    linarith only [h,congrArg (a.R^2 * ·) a.unit]
  exact (sq_eq_sq₀ (norm_nonneg _) a.posR.le).mp he

namespace Close

variable {a : Pair} {z w : ℂ}

theorem one_axis (h : a.Close z w) :
    ‖z-a.plus‖ < a.goal-a.e ∧ ‖w-a.minus‖ < a.goal-a.e := by
  constructor
  · simpa [weighted] using h 1 0 zero_le_one le_rfl le_rfl zero_le_one
  · rw [norm_sub_rev]
    simpa [weighted] using h 0 1 le_rfl zero_le_one zero_le_one le_rfl

theorem real_parts (h : a.Close z w) : 0 < z.re ∧ 0 < w.re := by
  obtain ⟨hz,hw⟩ := h.one_axis
  have h1 := projection (z-a.plus) (a := -1) (b := 0) (by norm_num)
  have h2 := projection (w-a.minus) (a := -1) (b := 0) (by norm_num)
  simp only [Complex.sub_re] at h1 h2
  change -(1:ℝ)* (z.re-a.R*a.c)+0*(z-a.plus).im ≤ _ at h1
  change -(1:ℝ)* (w.re-a.R*a.c)+0*(w-a.minus).im ≤ _ at h2
  constructor
  · linarith only [h1,hz,a.goal_le,a.pose]
  · linarith only [h2,hw,a.goal_le,a.pose]

theorem projected (h : a.Close z w) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h1 : p = 1 ∨ q = 1) :
    ∃ u : ℝ, u^2+(-a.c)^2 = 1 ∧
      a.e < u*(weighted p q z w).re+(-a.c)*(weighted p q z w).im := by
  have hh := h p q hp hp' hq hq'
  rcases h1 with rfl|rfl
  · refine ⟨a.s,by simpa using a.unit,?_⟩
    have hn := (projection _ (a := -a.s) (b := a.c) (by simpa using a.unit)).trans_lt hh
    simp only [weighted,plus,minus,goal,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hn ⊢
    linarith only [hn]
  · refine ⟨-a.s,by simpa using a.unit,?_⟩
    have hn := (projection _ a.unit).trans_lt hh
    simp only [weighted,plus,minus,goal,Complex.sub_re,Complex.sub_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hn ⊢
    linarith only [hn]

theorem separation (h : a.Close z w) {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h1 : p = 1 ∨ q = 1) :
    a.e < ‖weighted p q z w‖ := by
  obtain ⟨_,hu,hp⟩ := h.projected hp hp' hq hq' h1
  exact hp.trans_le (projection _ hu)

theorem clockwise (h : a.Close z w) : (conj w*z).im < 0 := by
  obtain ⟨hz,hw⟩ := h.real_parts
  let m := max z.re w.re
  have hm : 0 < m := hz.trans_le (le_max_left _ _)
  have h1 : w.re/m = 1 ∨ z.re/m = 1 := by
    rcases le_total z.re w.re with e|e
    · left
      rw [show m = w.re from max_eq_right e,div_self hw.ne']
    · right
      rw [show m = z.re from max_eq_left e,div_self hz.ne']
  obtain ⟨u,_,hu⟩ := h.projected (div_pos hw hm).le
    ((div_le_one hm).mpr (le_max_right _ _)) (div_pos hz hm).le
    ((div_le_one hm).mpr (le_max_left _ _)) h1
  have he : (weighted (w.re/m) (z.re/m) z w).re = 0 := by
    simp [weighted,Complex.mul_re]
    field_simp
    ring
  have hi : (weighted (w.re/m) (z.re/m) z w).im = (conj w*z).im/m := by
    simp [weighted,Complex.mul_im]
    field_simp
    ring
  rw [he,hi,mul_zero,zero_add,neg_mul] at hu
  by_contra! hn
  linarith only [hu,a.pose,mul_nonneg a.posc.le (div_nonneg hn hm.le)]

end Close
end Pair
end
end HeunSpectralTrees.Finite.High
