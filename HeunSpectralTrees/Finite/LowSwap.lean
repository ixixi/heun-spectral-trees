module

public import HeunSpectralTrees.LowRadial.Gap
public import HeunSpectralTrees.Finite.LowContinuation
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

/-! # A moving adjacent transposition in logarithmic coordinates -/

namespace HeunSpectralTrees.Finite.Low

open Set LowRadial Complex
open scoped Real

noncomputable section

variable {k : ℕ} {Q : Fin (k+1) → ℂ}

def jump (i : Fin (k+1)) : ℂ := if i = Fin.last k then 2*π*I else 0

def swapLog (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :=
  if j = i then Q (i+1) + jump i else if j = i+1 then Q i - jump i else Q j

theorem jump_exp (i : Fin (k+1)) : exp (jump i) = 1 := by
  unfold jump
  split_ifs
  · exact exp_two_pi_mul_I
  exact exp_zero

theorem swapLog_exp (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :
    exp (swapLog Q i j) = exp (Q (Equiv.swap i (i+1) j)) := by
  by_cases hj : j = i
  · simp [hj,swapLog,exp_add,jump_exp]
  by_cases hj' : j = i+1
  · subst j
    simp [swapLog,hj,exp_sub,jump_exp]
  rw [swapLog,ite_eq_right hj,ite_eq_right hj',Equiv.swap_apply_of_ne_of_ne hj hj']

theorem swapLog_continuous {q : ℝ → Fin (k+1) → ℂ} (hc : Continuous q) (i : Fin (k+1)) :
    Continuous (fun t => swapLog (q t) i) := by
  apply continuous_pi
  intro j
  unfold swapLog
  split_ifs <;> fun_prop

end
end HeunSpectralTrees.Finite.Low
