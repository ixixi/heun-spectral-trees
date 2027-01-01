module

public import HeunSpectralTrees.LowRadial.Radial

@[expose] public section

/-! # A half-angle chart for the specified order on coinciding rays -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
open scoped Real
noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)}

def tilt (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :=
  ((Q i).im - (Q j).im + (if i < j then 2*π else 0) - π) / 2

theorem tilt_cont (i j : Fin (k+1)) : Continuous (fun P => tilt P i j) := by
  unfold tilt
  fun_prop

theorem tilt_bound (hQ : Good Q) (i j : Fin (k+1)) : |tilt Q i j| ≤ π/2 := by
  have h (p q : Fin (k+1)) : (Q p).im ≤ (Q q).im + 2*π :=
    ((lifts_mono hQ.bounds p.le_last).trans (full_turn hQ.bounds)).trans
      (add_le_add_left (lifts_mono hQ.bounds (Fin.zero_le q)) _)
  rw [tilt,abs_le]
  split_ifs with hi
  · constructor <;> linarith [lifts_mono hQ.bounds hi.le,h j i]
  · constructor <;> linarith [lifts_mono hQ.bounds (not_lt.mp hi),h i j]

theorem tilt_strict (hQ : Q ∈ tube k) (h : j ≠ i) : |tilt Q i j| < π/2 := by
  have hb := (tube_good hQ).bounds
  have lt (p q : Fin (k+1)) (hpq : p < q) := strict_step hb (hQ p).1 hpq
  have le (p q : Fin (k+1)) : (Q p).im < (Q q).im + 2*π :=
    (before_end hb (hQ p).1).trans_le (add_le_add_left (lifts_mono hb (Fin.zero_le q)) _)
  rw [tilt,abs_lt]
  split_ifs with hi
  · constructor <;> linarith [lt _ _ hi,le j i]
  · constructor <;> linarith [lt _ _ (lt_of_le_of_ne (not_lt.mp hi) h),le i j]

def side (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :=
  1 - (t:ℂ) * exp (Q i - Q j)

def turned (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :=
  exp (-((tilt Q i j:ℂ)*I)) * side Q i j t

theorem phase_tilt (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :
    exp (-((tilt Q i j:ℂ)*I)) * exp (Q i-Q j) =
      -(Real.exp (Q i-Q j).re:ℂ) * exp ((tilt Q i j:ℂ)*I) := by
  rw [← exp_add,ofReal_exp,neg_mul,← exp_add]
  have he := re_add_im (Q i-Q j)
  rw [sub_im] at he
  by_cases h : i < j
  · have e : -((tilt Q i j:ℂ)*I) + (Q i-Q j) =
        ((Q i-Q j).re:ℂ) + (tilt Q i j:ℂ)*I - (π:ℂ)*I := by
      conv_lhs => rhs; rw [← he]
      simp only [tilt,ite_eq_left h,ofReal_div,ofReal_add,ofReal_sub,ofReal_mul,
        ofReal_ofNat]
      ring
    rw [e,exp_sub,exp_pi_mul_I,div_neg,div_one]
  · have e : -((tilt Q i j:ℂ)*I) + (Q i-Q j) =
        ((Q i-Q j).re:ℂ) + (tilt Q i j:ℂ)*I + (π:ℂ)*I := by
      conv_lhs => rhs; rw [← he]
      simp only [tilt,ite_eq_right h,add_zero,ofReal_div,ofReal_sub,ofReal_ofNat]
      ring
    rw [e,exp_add,exp_pi_mul_I,mul_neg_one]

theorem turned_re (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (t : ℝ) :
    (turned Q i j t).re = Real.cos (tilt Q i j) * (1 + t * Real.exp (Q i-Q j).re) := by
  rw [turned,side,mul_sub,mul_one,mul_left_comm _ (t:ℂ),phase_tilt]
  rw [show -((tilt Q i j:ℂ)*I) = ((-tilt Q i j:ℝ):ℂ)*I by simp]
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,neg_re,neg_im,zero_mul,sub_zero,
    exp_ofReal_mul_I_re,Real.cos_neg,neg_zero]
  ring

theorem turned_nonneg (hQ : Good Q) (i j : Fin (k+1)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (turned Q i j t).re := by
  rw [turned_re]
  obtain ⟨hl,hu⟩ := abs_le.mp (tilt_bound hQ i j)
  exact mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hl hu)
    (by positivity)

end
end HeunSpectralTrees.LowRadial
