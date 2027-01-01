module

public import HeunSpectralTrees.LowContact.SheetSwap

@[expose] public section

/-! # Invariance of the common normalization under a cyclic exchange -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low

variable {k : ℕ}

theorem swap_decomposition (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i j : Fin (k+1)) :
    swapLog Q i j = Q (interchange i j) + (if i=j then jump i else 0)
      - (if i+1=j then jump i else 0) := by
  by_cases h : j=i
  · subst j
    simp only [left_swap,swapLog,ite_true,ite_eq_right (next_ne hk i),sub_zero]
  by_cases h' : j=i+1
  · subst j
    simp only [right_swap,swapLog,ite_eq_right h,ite_eq_right (Ne.symm h),ite_true,add_zero]
  simp only [swapLog,ite_eq_right h,ite_eq_right h',ite_eq_right (Ne.symm h),
    ite_eq_right (Ne.symm h'),outside_swap h h',add_zero,sub_zero]

theorem swap_sum (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    ∑ j, swapLog Q i j = ∑ j, Q j := by
  simp_rw [swap_decomposition hk,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [Equiv.sum_comp]
  simp

theorem scalar_swap (hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    scalar (swapLog Q i) = scalar Q := by
  simp only [scalar,← Complex.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,swap_sum hk]

end Broken
end HeunSpectralTrees.LowContact.Motion
