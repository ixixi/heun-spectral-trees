module

public import HeunSpectralTrees.Finite.HighReference

@[expose] public section

/-! # Cyclic phase normalization at the seams -/

namespace HeunSpectralTrees.Finite.High

open scoped Real

noncomputable section

variable {k : ℕ}

def frames (k : ℕ) (a : ℂ) (i : Fin (k+1)) : ℂ := a*frameStep k ^ i.val

theorem frame_order (k : ℕ) : frameStep k ^ (k+1) = 1 := by
  have h : (↑(k+1:ℕ):ℂ)*(↑(2*argument k):ℂ) = 2*Real.pi := by
    have h' : (↑(k+1:ℕ):ℝ)*(2*argument k) = 2*π := by
      rw [argument,Nat.cast_add,Nat.cast_one]
      field_simp
    exact_mod_cast h'
  rw [frameStep,← Complex.exp_nat_mul,← mul_assoc,h,Complex.exp_two_pi_mul_I]

theorem frames_ne {a : ℂ} (ha : a ≠ 0) (i : Fin (k+1)) : frames k a i ≠ 0 :=
  mul_ne_zero ha (pow_ne_zero _ (Complex.exp_ne_zero _))

theorem frames_step (a : ℂ) (i : Fin (k+1)) :
    frames k a (i+1) = frames k a i*frameStep k := by
  by_cases hl : i = Fin.last k
  · rw [hl,Fin.last_add_one,frames,frames,Fin.val_zero,pow_zero,mul_one,
      Fin.val_last,mul_assoc,← pow_succ,frame_order,mul_one]
  have h : i.val + 1 < k+1 := by
    have h' : i.val ≠ k := fun e => hl (Fin.ext e)
    omega
  rw [frames,frames,Fin.val_add_one_of_lt' h,pow_succ,mul_assoc]

end
end HeunSpectralTrees.Finite.High
