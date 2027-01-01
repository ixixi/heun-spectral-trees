module

public import HeunSpectralTrees.Finite.LowExchange

@[expose] public section

/-! # Telescoping and cancellation on the two shores of a radial star -/

namespace HeunSpectralTrees.Finite.Low

open scoped ComplexConjugate
open Complex

noncomputable section

def increment (k : ℕ) := 1-(phase k 2)⁻¹

theorem increment_conj (k : ℕ) : conj (increment k) = 1-phase k 2 := by
  rw [increment,← phase_rev,map_sub,map_one,phase_conj,neg_neg]

theorem increment_pairing (k : ℕ) :
    increment k * conj (increment k) = ↑(4 * Real.sin (angle k)^2 : ℝ) := by
  have hn := phase_ne k 2
  rw [increment_conj,increment]
  calc
    _ = 2 - (phase k 2+conj (phase k 2)) := by
      rw [phase_conj,phase_rev]
      field_simp
      ring
    _ = _ := by
      rw [Complex.add_conj,phase,Complex.exp_ofReal_mul_I_re]
      norm_num only [Int.cast_ofNat,Real.cos_two_mul']
      push_cast
      linear_combination -2 * Complex.sin_sq_add_cos_sq (↑(angle k) : ℂ)

theorem increment_im (k : ℕ) :
    (increment k).im = 2 * Real.sin (angle k) * Real.cos (angle k) := by
  rw [increment,← phase_rev,← phase_conj,sub_im,one_im,conj_im,phase,
    Complex.exp_ofReal_mul_I_im]
  norm_num only [Int.cast_ofNat,Real.sin_two_mul]
  ring

theorem increment_ne {k : ℕ} (hk : k = 3 ∨ k = 4) : increment k ≠ 0 := by
  apply left_ne_zero_of_mul (b := conj (increment k))
  rw [increment_pairing]
  exact Complex.ofReal_ne_zero.mpr (by have := sin_pos hk; positivity)

def shoreEnd (k : ℕ) (P : ℂ) : List ℂ → ℂ
  | [] => P
  | v::xs => shoreEnd k (P+increment k*v) xs

def shoreSum (k : ℕ) (P : ℂ) : List ℂ → ℂ
  | [] => 0
  | v::xs => (-conj P + (phase k 2)⁻¹*conj (P+increment k*v))*v +
      shoreSum k (P+increment k*v) xs

theorem shore_end (k : ℕ) (P : ℂ) (xs : List ℂ) :
    shoreEnd k P xs = P + increment k * xs.sum := by
  induction xs generalizing P with
  | nil => simp [shoreEnd]
  | cons v xs ih => rw [shoreEnd,ih,List.sum_cons,mul_add,add_assoc]

theorem shore_step (k : ℕ) (P v : ℂ) :
    (-conj P + (phase k 2)⁻¹*conj (P+increment k*v))*v =
      -increment k*conj P*v - increment k*↑(normSq v) := by
  rw [map_add,map_mul,increment_conj,increment,Complex.normSq_eq_conj_mul_self]
  have hn := phase_ne k 2
  field_simp
  ring

theorem shore_sum (k : ℕ) (P : ℂ) (xs : List ℂ) :
    (shoreSum k P xs).im = (-increment k * conj P * xs.sum).im +
      2*Real.sin (angle k)*area k xs := by
  induction xs generalizing P with
  | nil => simp [shoreSum,area]
  | cons v xs ih =>
    have he : -increment k * conj (P+increment k*v) * xs.sum =
        -increment k * conj P * xs.sum -
        ↑(4*Real.sin (angle k)^2:ℝ) * (conj v * xs.sum) := by
      rw [map_add,map_mul,← increment_pairing]
      ring
    rw [shoreSum,shore_step,add_im,ih,he,List.sum_cons,mul_add,add_im,area,
      sub_im,sub_im,mul_im (increment k) _,mul_im (↑(4*Real.sin (angle k)^2:ℝ)) _,increment_im]
    simp only [ofReal_re,ofReal_im]
    ring

theorem shore_area {k : ℕ} (hk : k = 3 ∨ k = 4) (P : ℂ) (xs : List ℂ)
    (h : shoreEnd k P xs = P) :
    xs.sum = 0 ∧ (shoreSum k P xs).im/2 = Real.sin (angle k)*area k xs := by
  rw [shore_end,add_eq_left] at h
  have hz := (mul_eq_zero.mp h).resolve_left (increment_ne hk)
  refine ⟨hz,?_⟩
  rw [shore_sum,hz,mul_zero,zero_im]
  ring

end
end HeunSpectralTrees.Finite.Low
