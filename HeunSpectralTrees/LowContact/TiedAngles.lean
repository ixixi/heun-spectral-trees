module

public import HeunSpectralTrees.LowContact.SheetBanks
public import HeunSpectralTrees.Finite.LowFlip

@[expose] public section

/-! # Half-angle determination for an adjacent pair, including wrap-around -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i l m : Fin (k+1)}

theorem tilt_opposite (Q : Fin (k+1) → ℂ) (he : i ≠ l) :
    LowRadial.tilt Q i l = - LowRadial.tilt Q l i := by
  unfold LowRadial.tilt
  rcases he.lt_or_gt with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]; ring
  rw [ite_eq_right h.not_gt,ite_eq_left h]; ring

theorem tilt_after (hk : 0 < k) (h : LowRadial.gap Q i = 0) :
    LowRadial.tilt Q (i+1) i = -π/2 := by
  unfold LowRadial.tilt
  unfold LowRadial.gap at h
  rcases i.le_last.eq_or_lt with e|e
  · rw [e,Fin.last_add_one,ite_eq_left (show (0:Fin (k+1)) < Fin.last k by exact hk)]
    rw [ite_eq_left e,e,Fin.last_add_one] at h
    linarith
  have he : (i+1).val=i.val+1 := Fin.val_add_one_of_lt e
  rw [ite_eq_right (show ¬i+1 < i by omega)]
  rw [ite_eq_right e.ne] at h
  linarith

theorem tilt_before (hk : 0 < k) (h : LowRadial.gap Q i = 0) :
    LowRadial.tilt Q i (i+1) = π/2 := by
  rw [tilt_opposite _ (next_ne hk i).symm,tilt_after hk h];ring

theorem tilt_away (h : LowRadial.gap Q i = 0) (_hl : l ≠ i) (hl' : l ≠ i+1) :
    LowRadial.tilt Q i l = LowRadial.tilt Q (i+1) l := by
  unfold LowRadial.tilt
  unfold LowRadial.gap at h
  rcases i.le_last.eq_or_lt with e|e
  · have h₁ : ¬ i < l := not_lt.mpr (e.symm ▸ l.le_last)
    have h₂ : i+1 < l := by
      rw [e,Fin.last_add_one] at hl' ⊢
      exact lt_of_le_of_ne (Fin.zero_le _) hl'.symm
    rw [ite_eq_right h₁,ite_eq_left h₂]
    rw [ite_eq_left e] at h
    linarith
  have hv : (i+1).val=i.val+1 := Fin.val_add_one_of_lt e
  have he : (i < l) ↔ i+1 < l := by omega
  simp only [he]
  rw [ite_eq_right e.ne] at h
  linarith

theorem tilt_swap (h : LowRadial.gap Q i = 0) (l m : Fin (k+1)) :
    LowRadial.tilt (swapLog Q i) l m = LowRadial.tilt Q l m := by
  rw [LowRadial.tilt,LowRadial.tilt,swapLog_im h,swapLog_im h]

theorem good_swap (hQ : Good Q) (h : LowRadial.gap Q i = 0) : Good (swapLog Q i) := by
  refine ⟨fun l => by rw [gap_at_contact h];exact hQ.bounds l,?_⟩
  simp only [swapLog_exp]
  exact hQ.distinct.comp (Equiv.swap i (i+1)).injective

end Broken
end HeunSpectralTrees.LowContact.Motion
