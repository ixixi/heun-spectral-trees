module

public import HeunSpectralTrees.LowContact.TiedAngles

@[expose] public section

/-! # Length ratio and cyclic multiplier for a tied pair -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i : Fin (k+1)}

def cutRate (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) := Real.exp ((Q i).re-(Q (i+1)).re)

def winding (i : Fin (k+1)) := Complex.exp (jump i/k)

theorem winding_ne (i : Fin (k+1)) : winding i ≠ 0 := Complex.exp_ne_zero _

theorem winding_eq (i : Fin (k+1)) :
    winding i = if i=Fin.last k then phase k 2 else 1 := by
  unfold winding jump
  split_ifs
  · rw [phase,angle]
    congr 1
    push_cast;ring
  rw [zero_div,Complex.exp_zero]

theorem rate_pos (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) : 0 < cutRate Q i := Real.exp_pos _

theorem rate_inside (h : (Q i).re < (Q (i+1)).re) : cutRate Q i ∈ core :=
  ⟨rate_pos _ _, Real.exp_lt_one_iff.mpr (sub_neg.mpr h)⟩

theorem jump_real (i : Fin (k+1)) : (jump i).re = 0 := by unfold jump;split_ifs <;> simp

theorem rate_log (h : LowRadial.gap Q i = 0) :
    (↑(Real.log (cutRate Q i)):ℂ) = Q i - Q (i+1) - jump i := by
  rw [cutRate,Real.log_exp]
  apply Complex.ext
  · simp only [Complex.ofReal_re,Complex.sub_re,jump_real,sub_zero]
  rw [Complex.ofReal_im,Complex.sub_im,Complex.sub_im,jump_im]
  unfold LowRadial.gap at h
  linarith

theorem rate_tip (h : LowRadial.gap Q i = 0) :
    (cutRate Q i:ℂ)*tips Q (i+1) = tips Q i := by
  have hh := congrArg Complex.exp (rate_log h)
  rw [← Complex.ofReal_exp,Real.exp_log (rate_pos _ _),Complex.exp_sub,jump_exp,div_one,Complex.exp_sub] at hh
  exact (eq_div_iff (Complex.exp_ne_zero _)).mp hh

theorem rate_root (h : LowRadial.gap Q i = 0) :
    winding i * Complex.exp (Q (i+1)/k) * (cutRate Q i:ℂ)^((k:ℂ)⁻¹) =
      Complex.exp (Q i/k) := by
  have hn := Complex.ofReal_ne_zero.mpr (rate_pos Q i).ne'
  rw [winding,Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_log (rate_pos _ _).le,
    rate_log h,← Complex.exp_add,← Complex.exp_add]
  congr 1;ring

end Broken
end HeunSpectralTrees.LowContact.Motion
