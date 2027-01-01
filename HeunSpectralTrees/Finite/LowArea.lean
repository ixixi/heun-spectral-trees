module

public import HeunSpectralTrees.Finite.LowSigns
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-!
# The signed area on short closed lists

We use sin(π/k) times the signed form, avoiding cotangents. Two
sum-of-squares identities replace the Fourier calculation for lengths
three and four.
-/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Real Complex

noncomputable section

def phaseAngle (k : ℕ) : ℂ := Complex.exp ((angle k : ℂ) * Complex.I)

def area (k : ℕ) : List ℂ → ℝ
  | [] => 0
  | x :: xs => -2 * Real.sin (angle k) * (conj x * xs.sum).im -
      Real.cos (angle k) * normSq x + area k xs

theorem merge_area (k : ℕ) (v w : ℂ) (xs : List ℂ) :
    area k (v::w::xs) - area k ((v+w)::xs) =
      2 * (phaseAngle k * conj v * w).re := by
  simp only [area, List.sum_cons, map_add, add_mul, mul_add, add_im, normSq_add,
    phaseAngle, mul_re, mul_im, conj_re, conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

theorem area_three (a b : ℂ) :
    -4 * area 3 [a,b,-(a+b)] = normSq (2*a + (1-Complex.I*(√3 : ℝ))*b) := by
  have h : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num only [area, angle, Nat.cast_ofNat, Real.sin_pi_div_three, Real.cos_pi_div_three,
    List.sum_cons, List.sum_nil, normSq_apply, mul_re, mul_im, conj_re, conj_im,
    Complex.neg_re, Complex.neg_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
    ofReal_re, ofReal_im, zero_re, zero_im, one_re, one_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination -(b.re*b.re+b.im*b.im) * h

theorem area_four (a b c : ℂ) :
    -area 4 [a,b,c,-(a+b+c)] =
      (√2/2) * (normSq (a+c) + normSq (a+b-Complex.I*(b+c))) := by
  norm_num only [area, angle, Nat.cast_ofNat, Real.sin_pi_div_four, Real.cos_pi_div_four,
    List.sum_cons, List.sum_nil, normSq_apply, mul_re, mul_im, conj_re, conj_im,
    Complex.neg_re, Complex.neg_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
    zero_re, zero_im]
  ring

theorem short_closed {k : ℕ} (hk : k = 3 ∨ k = 4) (xs : List ℂ)
    (hlen : xs.length = k) (hs : xs.sum = 0) : area k xs ≤ 0 := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,rs⟩⟩⟩ <;> simp only [List.length_nil,
    List.length_cons] at hlen <;> try omega
  rcases hk with rfl|rfl
  · have hr : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rs
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have hc : c = -(a+b) := by linear_combination hs
    subst c
    have h := area_three a b
    linarith [normSq_nonneg (2*a + (1-Complex.I*(√3 : ℝ))*b)]
  · rcases rs with _|⟨d,rs⟩
    · simp at hlen
    simp only [List.length_cons] at hlen
    have hr : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rs
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs
    have hd : d = -(a+b+c) := by linear_combination hs
    subst d
    rw [← neg_nonneg, area_four]
    exact mul_nonneg (by positivity) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))

theorem adjacent_halfplane {k : ℕ} (hk : k = 3 ∨ k = 4) (v w : ℂ) (xs : List ℂ)
    (hlen : (v::w::xs).length = k+1) (hs : (v::w::xs).sum = 0)
    (ha : 0 < area k (v::w::xs)) : 0 < (phaseAngle k * conj v * w).re := by
  have hmerge : area k ((v+w)::xs) ≤ 0 := by
    apply short_closed hk
    · simp only [List.length_cons] at hlen ⊢
      omega
    · simpa only [List.sum_cons,add_assoc] using hs
  linarith [merge_area k v w xs]

end
end HeunSpectralTrees.Finite.Low
