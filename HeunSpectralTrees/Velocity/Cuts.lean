module
public import HeunSpectralTrees.Phase.Velocity
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Cumulative angular widths and the sector containing a point on the right. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Velocity

variable {n : ℕ} (w : Fin (n+1) → ℝ)

def cut (i : Fin (n+1)) := ∑ j ∈ Finset.Iio i, w j

theorem cut_zero : cut w 0 = 0 := by
  have e : Finset.Iio (0 : Fin (n+1)) = ∅ := by ext; simp
  simp [cut,e]

theorem cut_next (i : Fin (n+1)) :
    cut w i+w i = ∑ j ∈ Finset.Iic i, w j := by
  rw [← Finset.Iio_insert,Finset.sum_insert Finset.notMem_Iio_self,add_comm]
  rfl

theorem cut_last : cut w (Fin.last n)+w (Fin.last n) = ∑ j, w j := by
  have e : Finset.Iic (Fin.last n) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  rw [cut_next,e]

variable {w} (hw : ∀ i, 0 < w i)
include hw

theorem cut_nonneg (i : Fin (n+1)) : 0 ≤ cut w i :=
  Finset.sum_nonneg (fun j _ => (hw j).le)

theorem cut_le_sum (i : Fin (n+1)) : cut w i+w i ≤ ∑ j, w j := by
  rw [cut_next]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hw j).le)

theorem cut_le_cut {i j : Fin (n+1)} (h : i < j) :
    cut w i+w i ≤ cut w j := by
  rw [cut_next]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => (hw a).le)
  intro a ha
  exact Finset.mem_Iio.mpr ((Finset.mem_Iic.mp ha).trans_lt h)

omit hw in
theorem cover {z : ℝ} (hz : z ∈ Set.Ico 0 (∑ j, w j)) :
    ∃ i, z ∈ Set.Ico (cut w i) (cut w i+w i) := by
  let s := Finset.univ.filter (fun i => z < cut w i+w i)
  have hs : s.Nonempty := ⟨Fin.last n,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [cut_last]; exact hz.2⟩⟩
  let i := s.min' hs
  refine ⟨i,?_,(Finset.mem_filter.mp (Finset.min'_mem s hs)).2⟩
  by_cases e : i = 0
  · rw [e,cut_zero]; exact hz.1
  have ei : i.val ≠ 0 := fun he => e (Fin.ext he)
  let j : Fin (n+1) := ⟨i.val-1,by omega⟩
  have ej : j < i := by change i.val-1 < i.val; omega
  have h : Finset.Iio i = Finset.Iic j := by
    ext a
    rw [Finset.mem_Iio,Finset.mem_Iic]
    change a.val < i.val ↔ a.val ≤ i.val-1
    omega
  unfold cut
  rw [h,← cut_next]
  by_contra! hc
  exact (not_le_of_gt ej) (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))

end HeunSpectralTrees.Velocity
