module

public import HeunSpectralTrees.Finite.Orientation
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Clockwise turns and partial sums along a cyclic list -/

namespace HeunSpectralTrees.Finite

open scoped ComplexConjugate Real
open Fin.NatCast

noncomputable section

variable {k : ℕ}

def turns (V : Fin (k+1) → ℂ) (j : Fin (k+1)) : ℝ := -(V (j+1)/V j).arg

def Clockwise (V : Fin (k+1) → ℂ) : Prop :=
  ∀ j, (conj (V j)*V (j+1)).im < 0

def arc (V : Fin (k+1) → ℂ) (j : Fin (k+1)) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, turns V (j+(i : Fin (k+1)))

theorem arc_zero (V : Fin (k+1) → ℂ) (j : Fin (k+1)) : arc V j 0 = 0 := by
  simp [arc]

theorem arc_succ (V : Fin (k+1) → ℂ) (j : Fin (k+1)) (n : ℕ) :
    arc V j (n+1) = arc V j n + turns V (j+(n : Fin (k+1))) := Finset.sum_range_succ _ _

theorem arc_cycle (V : Fin (k+1) → ℂ) (j : Fin (k+1)) :
    arc V j (k+1) = ∑ i, turns V i := by
  rw [arc,← Fin.sum_univ_eq_sum_range]
  convert Equiv.sum_comp (Equiv.addLeft j) (turns V) using 1
  simp

namespace Clockwise

variable {V : Fin (k+1) → ℂ} (h : Clockwise V)
include h

theorem nz (j : Fin (k+1)) : V j ≠ 0 := by
  intro hj
  simpa [hj] using h j

theorem ratio (j : Fin (k+1)) : (V (j+1)/V j).im < 0 := by
  rw [Complex.div_im,← sub_div]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr (h.nz j))
  have hj := h j
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im] at hj
  linarith only [hj]

theorem pos (j : Fin (k+1)) : 0 < turns V j :=
  neg_pos.mpr (Complex.arg_neg_iff.mpr (h.ratio j))

omit h in
theorem lt_pi (j : Fin (k+1)) : turns V j < π := by
  unfold turns
  linarith only [Complex.neg_pi_lt_arg (V (j+1)/V j)]

theorem increasing (j : Fin (k+1)) : StrictMono (arc V j) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [arc_succ]
  exact lt_add_of_pos_right _ (h.pos _)

theorem angle (j : Fin (k+1)) (n : ℕ) :
    (arc V j n : Real.Angle) = (V j).arg - (V (j+(n : Fin (k+1)))).arg := by
  induction n with
  | zero => simp [arc_zero]
  | succ n ih =>
    rw [arc_succ, Real.Angle.coe_add,ih,turns,Real.Angle.coe_neg,
      Complex.arg_div_coe_angle (h.nz _) (h.nz _),Nat.cast_succ,← add_assoc j]
    abel

theorem integral : ∃ n : ℤ, n • (2*π) = ∑ i, turns V i := by
  apply Real.Angle.coe_eq_zero_iff.mp
  rw [← arc_cycle V 0, h.angle, Fin.natCast_self, add_zero, sub_self]

end Clockwise

end
end HeunSpectralTrees.Finite
