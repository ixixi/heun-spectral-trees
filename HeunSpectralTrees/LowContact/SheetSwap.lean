module

public import HeunSpectralTrees.LowContact.TiedAngles

@[expose] public section

/-! # The transposition preserves the other branch choices -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q P : Fin (k+1) → ℂ} {i l m a b : Fin (k+1)} {t r : ℝ}

def interchange (i : Fin (k+1)) := Equiv.swap i (i+1)

theorem left_swap (i : Fin (k+1)) : interchange i i = i+1 := Equiv.swap_apply_left _ _
theorem right_swap (i : Fin (k+1)) : interchange i (i+1) = i := Equiv.swap_apply_right _ _

theorem outside_swap (hl : l ≠ i) (hl' : l ≠ i+1) : interchange i l=l :=
  Equiv.swap_apply_of_ne_of_ne hl hl'

theorem swap_tip (Q : Fin (k+1) → ℂ) (i l : Fin (k+1)) :
    tips (swapLog Q i) (interchange i l) = tips Q l := by
  simp [tips,interchange,swapLog_exp]

theorem side_formula (Q : Fin (k+1) → ℂ) (i m : Fin (k+1)) (t : ℝ) :
    LowRadial.side Q i m t = 1-(t:ℂ)*tips Q i/tips Q m := by
  rw [LowRadial.side,Complex.exp_sub,mul_div_assoc];rfl

theorem side_swap (Q : Fin (k+1) → ℂ) (i l m : Fin (k+1)) (t : ℝ) :
    LowRadial.side (swapLog Q i) (interchange i l) (interchange i m) t =
      LowRadial.side Q l m t := by
  rw [side_formula,side_formula,swap_tip,swap_tip]

theorem tilt_off_pair (h : LowRadial.gap Q i = 0) (hl : l = i → m ≠ i+1)
    (hm : l = i+1 → m ≠ i) :
    LowRadial.tilt Q (interchange i l) (interchange i m) = LowRadial.tilt Q l m := by
  by_cases e : l=m
  · subst m; simp [LowRadial.tilt]
  by_cases x : l=i
  · subst l
    rw [left_swap,outside_swap (Ne.symm e) (hl rfl),tilt_away h (Ne.symm e) (hl rfl)]
  by_cases y : l=i+1
  · subst l
    rw [right_swap,outside_swap (hm rfl) (Ne.symm e),tilt_away h (hm rfl) (Ne.symm e)]
  rw [outside_swap x y]
  by_cases u : m=i
  · subst m
    rw [left_swap,tilt_opposite _ y,tilt_opposite _ x,tilt_away h x y]
  by_cases v : m=i+1
  · subst m
    rw [right_swap,tilt_opposite _ x,tilt_opposite _ y,tilt_away h x y]
  rw [outside_swap u v]

theorem same_sheet (ht : LowRadial.tilt P a b = LowRadial.tilt Q l m)
    (hs : LowRadial.side P a b r = LowRadial.side Q l m t) :
    sheet P a b r = sheet Q l m t := by
  simp only [sheet,turned,ht,hs]

theorem preserved_sheet (h : LowRadial.gap Q i = 0) (hl : l = i → m ≠ i+1)
    (hm : l = i+1 → m ≠ i) (t : ℝ) :
    sheet (swapLog Q i) (interchange i l) (interchange i m) t = sheet Q l m t :=
  same_sheet ((tilt_swap h _ _).trans (tilt_off_pair h hl hm)) (side_swap Q i l m t)

end Broken
end HeunSpectralTrees.LowContact.Motion
