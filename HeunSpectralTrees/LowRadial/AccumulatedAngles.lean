module

public import HeunSpectralTrees.LowRadial.FanParameter
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! # Prescribing normalized ends by successive positive widths -/

namespace HeunSpectralTrees.LowRadial
open Set Geometry Selection HeunSpectralTrees.Finite Real
noncomputable section

variable {k : ℕ} {w : Fin (k+1) → ℝ}

def beforeAngle (w : Fin (k+1) → ℝ) (i : Fin (k+1)) := ∑ j ∈ Finset.Iio i, w j

def assignedEnd (w : Fin (k+1) → ℝ) (i : Fin (k+1)) := phase (beforeAngle w i)

theorem before_zero (w : Fin (k+1) → ℝ) : beforeAngle w 0 = 0 := by
  simp [beforeAngle,show Finset.Iio (0:Fin (k+1)) = ∅ by ext x; simp]

theorem before_strict (hw : ∀ j, 0 < w j) : StrictMono (beforeAngle w) := by
  intro i j hij
  have h : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
    rw [Finset.Iio_insert]
    exact fun l hl => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hl).trans_lt hij)
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (f := w) h
    (fun l _ _ => (hw l).le)
  rw [Finset.sum_insert (by simp)] at hp
  exact (lt_add_of_pos_left _ (hw i)).trans_le hp

theorem before_total (hw : ∀ j, 0 < w j) (i : Fin (k+1)) :
    beforeAngle w i < ∑ j, w j := by
  have hp := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
    (Finset.subset_univ (insert i (Finset.Iio i))) (fun l _ _ => (hw l).le)
  rw [Finset.sum_insert (by simp)] at hp
  exact (lt_add_of_pos_left _ (hw i)).trans_le hp

theorem assigned_sorted (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 2*π) :
    SortedEnds (assignedEnd w) :=
  ⟨beforeAngle w,before_zero w,before_strict hw,fun i => ⟨(before_total hw i).trans_eq hs,rfl⟩⟩

theorem before_next (hs : ∑ j, w j = 2*π) (i : Fin (k+1)) :
    w i + beforeAngle w i = beforeAngle w (i+1) + detour i := by
  have hh : w i + beforeAngle w i = ∑ j ∈ Finset.Iic i, w j := by
    rw [← Finset.Iio_insert,Finset.sum_insert (by simp)];rfl
  rw [hh]
  by_cases he : i = Fin.last k
  · subst i
    have hu : Finset.Iic (Fin.last k) = Finset.univ := by
      ext j; simp [Fin.le_last]
    rw [hu,hs,Fin.last_add_one,before_zero,zero_add,detour,ite_eq_left rfl]
  have hi : i.val+1 < k+1 := by
    have h : i.val ≠ k := fun e => he (Fin.ext e)
    omega
  rw [detour,ite_eq_right he,add_zero,beforeAngle,Fin.Iio_add_one_eq_Iic hi]

theorem assigned_next (hs : ∑ j, w j = 2*π) (i : Fin (k+1)) :
    phase (w i) * assignedEnd w i = assignedEnd w (i+1) := by
  rw [assignedEnd,assignedEnd,← phase_add,before_next hs,← detour_phase]

end
end HeunSpectralTrees.LowRadial
