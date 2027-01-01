module

public import HeunSpectralTrees.LowRadial.Bank
public import HeunSpectralTrees.LowRadial.RayPhase

@[expose] public section

/-! # The two boundary values at a fixed tip -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.Finite.Low
open scoped Real
noncomputable section

variable {k : ℕ}

def tipParameter (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) (x : ℝ) :=
  Real.exp (x-(Q i).re)

def plusRoot (k : ℕ) (r : ℝ) :=
  exp (((π:ℂ)/2*I)*(-((k:ℂ)⁻¹))) * (-I*(r:ℂ))^(-((k:ℂ)⁻¹))

theorem root_arg {r : ℝ} (hr : r ≠ 0) (b : ℝ) (h : π/2+(-I*(r:ℂ)).arg = b) :
    plusRoot k r = exp ((-(b/(k:ℝ)):ℝ)*I) * (↑(|r|^(-((k:ℝ)⁻¹))):ℂ) := by
  have hn : -I*(r:ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast hr)
  have hh : ‖-I*(r:ℂ)‖ = |r| := by simp
  rw [plusRoot,cpow_def_of_ne_zero hn,Complex.log,hh,← exp_add,
    Real.rpow_def_of_pos (abs_pos.mpr hr),ofReal_exp,← exp_add]
  rw [← h]
  congr 1
  push_cast
  ring

theorem root_positive {r : ℝ} (hr : 0 < r) :
    plusRoot k r = (↑(|r|^(-((k:ℝ)⁻¹))):ℂ) := by
  have ha : (-I*(r:ℂ)).arg = -(π/2) := by rw [arg_eq_neg_pi_div_two_iff];simp [hr]
  rw [root_arg hr.ne' 0 (by rw [ha,add_neg_cancel])]
  simp

theorem root_negative {r : ℝ} (hr : r < 0) :
    plusRoot k r = phase k (-1) * (↑(|r|^(-((k:ℝ)⁻¹))):ℂ) := by
  have ha : (-I*(r:ℂ)).arg = π/2 := by rw [arg_eq_pi_div_two_iff];simp [hr]
  rw [root_arg hr.ne π (by rw [ha];ring)]
  simp [phase,angle]

theorem low_exp (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (x : ℝ) :
    exp ((x:ℂ)+(lo Q i:ℂ)*I-Q j) = ↑(tipParameter Q i x)*exp (Q i-Q j) := by
  rw [tipParameter,ofReal_exp,← exp_add,ofReal_sub]
  congr 1
  apply Complex.ext <;> simp [lo]

theorem low_factor (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (x : ℝ) :
    factor Q i j ((x:ℂ)+(lo Q i:ℂ)*I) = sheet Q i j (tipParameter Q i x) := by
  unfold factor sheet turned side
  simp only [add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,low_exp]
  rfl

theorem high_bank (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :
    bank Q (i-1) j (hi Q (i-1)) = if j = i then π/2 else tilt Q i j := by
  have he : i-1+1 = i := sub_add_cancel _ _
  by_cases h : i-1 = Fin.last k
  · have hi : i = 0 := he.symm.trans (by rw [h,Fin.last_add_one])
    rw [bank,HeunSpectralTrees.LowRadial.hi,h,Fin.last_add_one,ite_eq_left rfl,
      ite_eq_right (not_lt.mpr j.le_last),hi]
    by_cases hj : j = 0
    · rw [ite_eq_left hj,hj];ring
    · rw [ite_eq_right hj,tilt,ite_eq_left (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))]
      ring
  have hlt := lt_of_le_of_ne (i-1).le_last h
  have hv : (i-1).val+1 = i.val := by simpa only [Fin.val_add_one_of_lt hlt] using congrArg Fin.val he
  rw [bank,hi,he,ite_eq_right h]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left (show i-1 < i by omega),ite_eq_left rfl]
    ring
  rw [ite_eq_right e,tilt,if_congr (show i-1 < j ↔ i < j by omega) rfl rfl]
  ring

end
end HeunSpectralTrees.LowRadial
