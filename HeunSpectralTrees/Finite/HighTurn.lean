module

public import HeunSpectralTrees.Finite.HighAngle

@[expose] public section

/-! # Passage from the uniform gap to the turn of adjacent axes -/

namespace HeunSpectralTrees.Finite.High

open scoped ComplexConjugate

noncomputable section

variable {k : ℕ}

theorem argument_small (hk : 5 ≤ k) : argument k ≤ Real.pi / 6 := by
  have hm : (5:ℝ) ≤ k := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem sin_angle (hk : 5 ≤ k) : 0 < Real.sin (argument k) :=
  Real.sin_pos_of_pos_of_lt_pi (argument_pos k) (by linarith [Real.pi_pos,argument_small hk])

def nominal (hk : 5 ≤ k) : Pair where
  R := ((k:ℝ)+1)*(Real.sin (argument k)/argument k)
  s := Real.sin (argument k)
  c := Real.cos (argument k)
  e := 2/100
  posR := mul_pos (by positivity) (div_pos (sin_angle hk) (argument_pos k))
  poss := sin_angle hk
  posc := Real.cos_pos_of_mem_Ioo <| by
    constructor <;> linarith [Real.pi_pos,argument_pos k,argument_small hk]
  pose := by norm_num
  unit := Real.sin_sq_add_cos_sq _
  arc := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos,argument_pos k]) (by linarith [Real.pi_pos]) (argument_small hk)
    rw [Real.sin_pi_div_six] at h
    linarith only [h]

theorem radius_le (hk : 5 ≤ k) : (nominal hk).R ≤ (k:ℝ)+1 :=
  mul_le_of_le_one_right (by positivity) <|
    (div_le_one (argument_pos k)).mpr (Real.sin_le (argument_pos k).le)

theorem goal_eq (hk : 5 ≤ k) : (nominal hk).goal = target k := by
  unfold target Pair.goal
  rw [Real.sin_two_mul]
  simp only [nominal]
  ring

theorem turn {z w : ℂ} {hk : 5 ≤ k} (h : (nominal hk).Close z w) :
    (conj w*z).im < 0 ∧ 1/100/((k:ℝ)+1) < -(z/w).arg ∧ -(z/w).arg < Real.pi := by
  refine ⟨h.clockwise,?_,by linarith only [Complex.neg_pi_lt_arg (z/w)]⟩
  have he : 2/100 < 2*(nominal hk).R*(-(z/w).arg) := h.angle
  have hm := mul_le_mul_of_nonneg_right (radius_le hk) (neg_pos.mpr h.arg_negative).le
  rw [div_lt_iff₀ (by positivity)]
  linarith only [he,hm]

theorem axis_turn {a v w : ℂ} {p q : ℝ} {hk : 5 ≤ k}
    (ha : a ≠ 0) (hp : 0 < p) (hq : 0 < q)
    (h : (nominal hk).Close (a*((p:ℂ)*v)) (a*((q:ℂ)*w))) :
    (conj w*v).im < 0 ∧ 1/100/((k:ℝ)+1) < -(v/w).arg ∧ -(v/w).arg < Real.pi := by
  obtain ⟨ho,hl,hu⟩ := turn h
  rw [factor_orientation ha] at ho
  have hr : (a*((p:ℂ)*v)/(a*((q:ℂ)*w))).arg = (v/w).arg := by
    rw [mul_div_mul_left _ _ ha,mul_div_mul_comm,← Complex.ofReal_div,
      Complex.arg_real_mul _ (div_pos hp hq)]
  rw [hr] at hl hu
  refine ⟨?_,hl,hu⟩
  rw [map_mul, Complex.conj_ofReal, show ↑q * conj w * (↑p*v) =
    ((↑q:ℂ)*↑p)*(conj w*v) by ring, ← Complex.ofReal_mul,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at ho
  exact neg_of_mul_neg_right ho (mul_pos hq hp).le

end
end HeunSpectralTrees.Finite.High
