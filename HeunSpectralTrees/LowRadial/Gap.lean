module
public import HeunSpectralTrees.LowRadial.Strip
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaps of the lifted logarithmic positions -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.LowRadial
open Complex Real Set Filter Topology

variable {k : ℕ}

def gap (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :=
  (Q (i+1)).im-(Q i).im+(if i=Fin.last k then 2*π else 0)

/-- Arguments are in cyclic order. Coincident directions are allowed when the points differ. -/
structure Good (Q : Fin (k+1) → ℂ) : Prop where
  bounds : ∀ i, gap Q i ∈ Icc 0 π
  distinct : Function.Injective (fun i => Complex.exp (Q i))

def free (Q : Fin (k+1) → ℂ) :=
  Finset.univ.filter (fun i => gap Q i ∈ Ioo 0 π)

def slide (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) (ζ : ℂ) (r : Fin (k+1)) :=
  Q r + if i < r ∧ r ≤ j then ζ else 0

def lower (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) := max (-gap Q i) (gap Q j-π)

def upper (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) := min (π-gap Q i) (gap Q j)

theorem gap_sum (Q : Fin (k+1) → ℂ) : ∑ i, gap Q i = 2*π := by
  have he : ∑ i, (Q (i+1)).im = ∑ i, (Q i).im := Equiv.sum_comp (Equiv.addRight 1) (fun i => (Q i).im)
  unfold gap
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,he]
  simp

theorem slide_zero (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) : slide Q i j 0 = Q := by
  funext r
  simp [slide]

theorem slide_cont (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) : Continuous (slide Q i j) := by
  apply continuous_pi
  intro r
  by_cases h : i < r ∧ r ≤ j
  · simp [slide,h]; fun_prop
  · simp [slide,h]; exact continuous_const

theorem free_iff {Q : Fin (k+1) → ℂ} {i : Fin (k+1)} :
    i ∈ free Q ↔ gap Q i ∈ Ioo 0 π := by simp [free]

theorem gap_slide (Q : Fin (k+1) → ℂ) {i j : Fin (k+1)} (h : i < j)
    (ζ : ℂ) (r : Fin (k+1)) :
    gap (slide Q i j ζ) r = gap Q r +
      if r = i then ζ.im else if r = j then -ζ.im else 0 := by
  unfold gap slide
  by_cases he : r = Fin.last k
  · subst r
    rw [Fin.last_add_one]
    have h₁ : ¬ i < (0 : Fin (k+1)) := not_lt.mpr (Fin.zero_le _)
    have h₂ : Fin.last k ≠ i := (h.trans_le j.le_last).ne'
    by_cases h₃ : Fin.last k = j
    · simp [h₁,h₃,h,h.ne']; ring
    · have h₄ : ¬ Fin.last k ≤ j := not_le.mpr (lt_of_le_of_ne j.le_last (Ne.symm h₃))
      simp [h₁,h₂,h₃,h₄]
  · have hr := Fin.val_add_one_of_lt (lt_of_le_of_ne r.le_last he)
    have h₁ : (i < r+1 ∧ r+1 ≤ j) ↔ i ≤ r ∧ r < j := by
      simp only [Fin.lt_def,Fin.le_def,hr]
      omega
    rw [if_congr h₁ rfl rfl]
    split_ifs <;> first | omega | (simp only [add_im,zero_im]; ring)

end HeunSpectralTrees.LowRadial
