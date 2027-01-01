module

public import HeunSpectralTrees.LowContact.FaceDifference

@[expose] public section

/-! # The strict angle inequality at entry -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole} {s t : ℝ}

namespace Face
variable (d : Face Q i)
include d

theorem no_crossing (h₁ : cutRate Q i * s < 1)
    (h₂ : t < cutRate Q i) :
    bankAngle Q (second i) i t - bankAngle Q i (second i) s = 0 := by
  have ha := bankAngle_zero d.good (sub_pos.mpr h₁) (side_near d.left s)
  have hb := bankAngle_zero d.good (sub_pos.mpr
    ((div_lt_one (rate_pos _ _)).mpr h₂)) (side_far d.left t)
  rw [ha,hb,sub_zero]

theorem crossing_le (hs : s ∈ core) (ht : t ∈ core) :
    bankAngle Q (second i) i t - bankAngle Q i (second i) s ≤ 1 := by
  obtain ⟨l,hl⟩ := tied_step (by decide) d.good d.left
  linarith [(hl s hs).1.1,(hl t ht).2.2]

theorem force_rear (hr : cutRate Q i ≤ 1) : opening Q (fifth i) + rearSpan Q i < 1 := by
  by_contra! hh
  have h₁ := d.rear₂.back.2
  have h₂ := d.front₁.front.1
  have he : reach Q (second i) (fifth i) + max 0 (1-rearSpan Q i) < 1 := by
    rcases le_total 0 (1-rearSpan Q i) with h|h
    · rw [max_eq_right h];linarith
    rw [max_eq_left h];linarith [d.rear.1]
  have he' : -reach Q i (third i) + max 0 (1-frontSpan Q i) < 2 := by
    rcases le_total 0 (1-frontSpan Q i) with h|h
    · rw [max_eq_right h];linarith [d.front.1,d.front_pos]
    rw [max_eq_left h];linarith [d.front.1]
  apply (max_lt (show 1 + (reach Q (second i) (fifth i) + max 0 (1-rearSpan Q i)) < 2 by
    linarith) he').not_ge
  apply d.jump_bound
  intro s hs t ht
  rcases le_total (cutRate Q i * s) t with h|h
  · apply le_trans _ (le_max_left _ _)
    linarith [d.increase hs ht h,d.crossing_le hs ht]
  apply le_trans _ (le_max_right _ _)
  have hb := mul_lt_of_lt_one_right (rate_pos Q i) hs.2
  linarith [d.decrease hs ht h,d.no_crossing (hb.trans_le hr) (h.trans_lt hb)]

theorem force_front (hr : 1 ≤ cutRate Q i) : opening Q (second i) + frontSpan Q i < 1 := by
  by_contra! hh
  have h₁ := d.rear₂.back.2
  have h₂ := d.front₁.front.1
  have he : reach Q (second i) (fifth i) + max 0 (1-rearSpan Q i) < 2 := by
    rcases le_total 0 (1-rearSpan Q i) with h|h
    · rw [max_eq_right h];linarith [d.rear.1,d.rear_pos]
    rw [max_eq_left h];linarith [d.rear.1]
  have he' : -reach Q i (third i) + max 0 (1-frontSpan Q i) < 1 := by
    rcases le_total 0 (1-frontSpan Q i) with h|h
    · rw [max_eq_right h];linarith
    rw [max_eq_left h];linarith [d.front.1]
  apply (max_lt he (show 1 + (-reach Q i (third i) + max 0 (1-frontSpan Q i)) < 2 by
    linarith)).not_ge
  apply d.jump_bound
  intro s hs t ht
  rcases le_total (cutRate Q i * s) t with h|h
  · apply le_trans _ (le_max_left _ _)
    linarith [d.increase hs ht h,d.no_crossing (h.trans_lt ht.2) (ht.2.trans_le hr)]
  apply le_trans _ (le_max_right _ _)
  linarith [d.decrease hs ht h,d.crossing_le hs ht]

end Face

end Broken
end HeunSpectralTrees.LowContact.Motion
