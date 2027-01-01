module

public import HeunSpectralTrees.LowContact.BankAverage
public import HeunSpectralTrees.LowContact.PrefixCut

@[expose] public section

/-! # One step of angular variation for a tied pair -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {k : ℕ} {Q : Fin (k+1) → ℂ} {i j : Fin (k+1)} {t : ℝ}

theorem tilt_next_gap (_hk : 0 < k) (Q : Fin (k+1) → ℂ) (i : Fin (k+1)) :
    LowRadial.tilt Q i (i+1) = (π-LowRadial.gap Q i)/2 := by
  unfold LowRadial.tilt LowRadial.gap
  rcases i.le_last.eq_or_lt with e|e
  · rw [ite_eq_left e,e,Fin.last_add_one,ite_eq_right (not_lt.mpr (Fin.zero_le _))];ring
  have he : (i+1).val=i.val+1 := Fin.val_add_one_of_lt e
  rw [ite_eq_left (show i < i+1 by omega),ite_eq_right e.ne];ring

theorem tied_step (hk : 0 < k) (hQ : Good Q) (h : LowRadial.gap Q i = 0) :
    ∃ l, ∀ t ∈ core, bankAngle Q i (i+1) t ∈ Icc l (l+1) ∧
      bankAngle Q (i+1) i t ∈ Icc l (l+1) := by
  have hf := tilt_before hk h
  have hb := tilt_after hk h
  have hi : -2*LowRadial.tilt Q i (i+1)/π = -1 := by
    rw [hf,div_eq_iff pi_pos.ne'];ring
  have hj : -2*LowRadial.tilt Q (i+1) i/π = 1 := by
    rw [hb,div_eq_iff pi_pos.ne'];ring
  rcases le_total (cutRate Q i) 1 with hr|hr
  · refine ⟨0,fun t ht => ?_⟩
    have he := bankAngle_pos hQ ht.1 (show LowRadial.tilt Q (i+1) i ≤ 0 by rw [hb];linarith [pi_pos])
    rw [hj] at he
    rw [bankAngle_zero hQ (sub_pos.mpr
      ((mul_le_of_le_one_left ht.1.le hr).trans_lt ht.2)) (side_near h t),zero_add]
    exact ⟨⟨le_rfl,zero_le_one⟩,he⟩
  refine ⟨-1,fun t ht => ?_⟩
  have he := bankAngle_neg hQ ht.1 (show 0 ≤ LowRadial.tilt Q i (i+1) by rw [hf];positivity)
  rw [hi] at he
  rw [bankAngle_zero hQ (sub_pos.mpr ((div_lt_one (rate_pos Q i)).mpr (ht.2.trans_le hr)))
    (side_far h t),neg_add_cancel]
  exact ⟨he,⟨by norm_num,le_rfl⟩⟩

theorem edge_limits (hQ : Good Q) (ht : t ∈ core) {x : ℝ} (hx : x < π)
    (he : LowRadial.tilt Q i j = (π-x)/2) :
    bankAngle Q i j t ∈ Icc (x/π-1) 0 := by
  have h := bankAngle_neg hQ ht.1 (show 0 ≤ LowRadial.tilt Q i j by rw [he];linarith)
  rwa [he,show -2*((π-x)/2)/π = x/π-1 by have := pi_pos.ne';field_simp;ring] at h

theorem reverse_limits (hQ : Good Q) (ht : t ∈ core) {x : ℝ} (hx : x < π)
    (he : LowRadial.tilt Q i j = -((π-x)/2)) :
    bankAngle Q i j t ∈ Icc 0 (1-x/π) := by
  have h := bankAngle_pos hQ ht.1 (show LowRadial.tilt Q i j ≤ 0 by rw [he];linarith)
  rwa [he,show -2*(-((π-x)/2))/π = 1-x/π by have := pi_pos.ne';field_simp] at h

end Broken
end HeunSpectralTrees.LowContact.Motion
