module

public import HeunSpectralTrees.LowContact.PrefixCut

@[expose] public section

/-! # A change of bank occurs only past the nearer pole -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i l : Fin (k+1)} {t : ℝ}

theorem banks_swap (Q : Fin (k+1) → ℂ) (i l : Fin (k+1)) (t : ℝ) :
    banks (swapLog Q i) (interchange i l) t =
      ∏ m, sheet (swapLog Q i) (interchange i l) (interchange i m) t :=
  (Equiv.prod_comp (interchange i) (sheet (swapLog Q i) (interchange i l) · t)).symm

theorem banks_other (h : LowRadial.gap Q i = 0) (hl : l ≠ i) (hl' : l ≠ i+1) (t : ℝ) :
    banks (swapLog Q i) l t = banks Q l t := by
  have h₀ := banks_swap Q i l t
  rw [outside_swap hl hl'] at h₀
  rw [h₀,banks]
  apply Finset.prod_congr rfl
  intro m _
  simpa only [outside_swap hl hl'] using preserved_sheet h
    (l := l) (m := m) (fun e => False.elim (hl e)) (fun e => False.elim (hl' e)) t

theorem banks_near (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (hr : (Q i).re < (Q (i+1)).re) (ht : t ∈ core) :
    banks (swapLog Q i) (i+1) t = banks Q i t := by
  rw [← left_swap i,banks_swap,banks]
  apply Finset.prod_congr rfl
  intro m _
  by_cases hm : m=i+1
  · subst m
    have hs := side_near h t
    have he := sub_pos.mpr (rate_mul hr ht).2
    exact (sheet_pos (good_swap hQ h) he ((side_swap Q i i (i+1) t).trans hs)).trans
      (sheet_pos hQ he hs).symm
  exact preserved_sheet h (fun _ => hm) (fun e => False.elim (next_ne hk i e.symm)) t

theorem banks_far (hk : 0 < k) (h : LowRadial.gap Q i = 0) {c : ℂ}
    (he : sheet Q (i+1) i t = c*sheet (swapLog Q i) i (i+1) t) :
    banks Q (i+1) t = c * banks (swapLog Q i) i t := by
  have h₀ := banks_swap Q i (i+1) t
  rw [right_swap i] at h₀
  rw [h₀,banks,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun m => sheet (swapLog Q i) i (interchange i m) t) (Finset.mem_univ i),
    left_swap,he,← mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  have hh := preserved_sheet h (l := i+1) (m := m)
    (fun e => False.elim (next_ne hk i e)) (fun _ => (Finset.mem_erase.mp hm).1) t
  rwa [right_swap,eq_comm] at hh

theorem banks_before (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0)
    (ht : t < cutRate Q i) :
    banks Q (i+1) t = banks (swapLog Q i) i t := by
  have he : 0 < 1-t/cutRate Q i := sub_pos.mpr ((div_lt_one (rate_pos _ _)).mpr ht)
  have hs := (side_swap Q i (i+1) i t).trans (side_far h t)
  rw [right_swap,left_swap] at hs
  have h' := (sheet_pos hQ he (side_far h t)).trans (sheet_pos (good_swap hQ h) he hs).symm
  simpa only [one_mul] using banks_far (t := t) hk h (c := 1) (by rw [one_mul,h'])

theorem banks_beyond (hk : 0 < k) (h : LowRadial.gap Q i = 0) (ht : cutRate Q i < t) :
    banks Q (i+1) t = phase k 2 * banks (swapLog Q i) i t := by
  have he : 0 < t/cutRate Q i-1 := sub_pos.mpr ((one_lt_div (rate_pos _ _)).mpr ht)
  have hh : LowRadial.side Q (i+1) i t = -(↑(t/cutRate Q i-1):ℂ) := by
    rw [side_far h,← Complex.ofReal_neg,neg_sub]
  have hs := (side_swap Q i (i+1) i t).trans hh
  rw [right_swap,left_swap] at hs
  exact banks_far hk h (change_bank he hh hs (tilt_after hk h) ((tilt_swap h _ _).trans
    (tilt_before hk h)))

end Broken
end HeunSpectralTrees.LowContact.Motion
