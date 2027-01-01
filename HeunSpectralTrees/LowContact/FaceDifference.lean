module

public import HeunSpectralTrees.LowContact.FaceRotation

@[expose] public section

/-! # Variation on the two ordered arms, according to the two radii -/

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

theorem toward_end (hs : s ∈ core) (ht : t ∈ core) (he : cutRate Q i * s ≤ t) :
    bankAngle Q (second i) (fourth i) t - bankAngle Q i (fourth i) s ≤
      max 0 (1-rearSpan Q i) := by
  rcases lt_or_ge (frontSpan Q i) 1 with h|h
  · obtain ⟨ha,hb⟩ := d.front_mid h
    exact (sub_nonpos.mpr (falling_pair d.good d.left ha hb hs ht he)).trans (le_max_left _ _)
  have h₁ := (mid_limits d.good ht (mid_right Q i)).2
  have h₂ := (mid_limits d.good hs d.mid_left).1
  rw [min_eq_right (by linarith)] at h₂
  rw [max_eq_left (by linarith)] at h₁
  apply le_trans _ (le_max_right _ _);linarith [d.span_sum]

theorem toward_start (hs : s ∈ core) (ht : t ∈ core) (he : t ≤ cutRate Q i * s) :
    bankAngle Q (second i) (fourth i) t - bankAngle Q i (fourth i) s ≤
      max 0 (1-frontSpan Q i) := by
  rcases lt_or_ge (rearSpan Q i) 1 with h|h
  · obtain ⟨ha,hb⟩ := d.back_mid h
    exact (sub_nonpos.mpr (rising_pair d.good d.left ha hb hs ht he)).trans (le_max_left _ _)
  have h₁ := (mid_limits d.good ht (mid_right Q i)).2
  have h₂ := (mid_limits d.good hs d.mid_left).1
  rw [min_eq_left (by linarith [d.span_sum])] at h₂
  rw [max_eq_right (by linarith [d.span_sum])] at h₁
  apply le_trans _ (le_max_right _ _);linarith

theorem increase (hs : s ∈ core) (ht : t ∈ core) (he : cutRate Q i * s ≤ t) :
    totalAngle Q (second i) t - totalAngle Q i s ≤
    bankAngle Q (second i) i t - bankAngle Q i (second i) s +
      reach Q (second i) (fifth i) + max 0 (1-rearSpan Q i) := by
  rw [split_first d.good hs,split_second d.good ht]
  linarith [d.toward_end hs ht he, falling_pair d.good d.left d.front₁ d.front hs ht he,
    (d.rear₂.back_steps d.good ht).2, (d.rear.back_steps d.good hs).1]

theorem decrease (hs : s ∈ core) (ht : t ∈ core) (he : t ≤ cutRate Q i * s) :
    totalAngle Q (second i) t - totalAngle Q i s ≤
    bankAngle Q (second i) i t - bankAngle Q i (second i) s -
      reach Q i (third i) + max 0 (1-frontSpan Q i) := by
  rw [split_first d.good hs,split_second d.good ht]
  linarith [d.toward_start hs ht he, rising_pair d.good d.left d.rear d.rear₂ hs ht he,
    (d.front.front_steps d.good ht).2, (d.front₁.front_steps d.good hs).1]

end Face

end Broken
end HeunSpectralTrees.LowContact.Motion
