module

public import HeunSpectralTrees.Finite.LowSwap

@[expose] public section

/-! # The crossing gap reverses and the other gaps agree at contact -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial Complex
open scoped Real

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

theorem next_ne (hk : 0 < k) (i : Fin (k+1)) : i+1 ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  rcases i.le_last.eq_or_lt with h | h
  · rw [h,Fin.last_add_one,Fin.val_zero,Fin.val_last] at hv
    omega
  rw [Fin.val_add_one_of_lt h] at hv
  omega

theorem swapLog_twice (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    swapLog (swapLog Q i) i = Q := by
  funext j
  by_cases h : j = i
  · simp [h,swapLog,next_ne hk]
  by_cases h' : j = i+1
  · simp [h',swapLog,next_ne hk]
  simp [swapLog,h,h']

theorem jump_im (i : Fin (k+1)) : (jump i).im = if i=Fin.last k then 2*π else 0 := by
  unfold jump
  split_ifs <;> simp

theorem gap_flip (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    gap (swapLog Q i) i = -gap Q i := by
  simp [gap,swapLog,next_ne hk,jump_im]
  ring

theorem swapLog_im {i : Fin (k+1)} (h : gap Q i = 0) (j : Fin (k+1)) :
    (swapLog Q i j).im = (Q j).im := by
  unfold gap at h
  by_cases h' : j = i
  · rw [swapLog,ite_eq_left h',h',add_im,jump_im]
    linarith
  by_cases h'' : j = i+1
  · rw [swapLog,ite_eq_right h',ite_eq_left h'',h'',sub_im,jump_im]
    linarith
  rw [swapLog,ite_eq_right h',ite_eq_right h'']

theorem gap_at_contact {i : Fin (k+1)} (h : gap Q i = 0) (j : Fin (k+1)) :
    gap (swapLog Q i) j = gap Q j := by rw [gap,gap,swapLog_im h,swapLog_im h]

theorem contact_of_gap {i : Fin (k+1)} (h : gap Q i = 0) :
    SameDirection (exp (Q (i+1))) (exp (Q i)) := by
  have hi : (Q (i+1)+jump i-Q i).im = 0 := by
    rw [sub_im,add_im,jump_im]
    unfold gap at h
    linarith
  have he : exp (Q (i+1))/exp (Q i) = (↑(Real.exp (Q (i+1)+jump i-Q i).re) : ℂ) := by
    rw [ofReal_exp,show ((Q (i+1)+jump i-Q i).re : ℂ) = Q (i+1)+jump i-Q i from
      Complex.ext rfl hi.symm,exp_sub,exp_add,jump_exp,mul_one]
  rw [SameDirection,he,ofReal_im,ofReal_re]
  exact ⟨rfl,Real.exp_pos _⟩

end
end HeunSpectralTrees.Finite.Low
