module

public import HeunSpectralTrees.LowContact.TwoFaces

@[expose] public section

/-! # Quantitative phase bounds at the four tied labels -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole} {s t : ℝ}

theorem step_left (d : Face Q i) (ht : t ∈ core) :
    -1 ≤ bankAngle Q i (second i) t := by
  obtain ⟨l,⟨ha,_⟩,hl⟩ := tied_bound d.good d.left
  exact ha.trans (hl t ht).1.1

theorem step_right (d : Face Q i) (ht : t ∈ core) :
    bankAngle Q (second i) i t ≤ 1 := by
  obtain ⟨l,⟨_,hb⟩,hl⟩ := tied_bound d.good d.left
  exact (hl t ht).2.2.trans (by linarith)

namespace TwoFaces
variable (d : TwoFaces Q i)
include d

theorem middle_left (ht : t ∈ core) :
    -2 ≤ totalAngle Q (second i) t ∧ totalAngle Q (second i) t ≤
      1 + reach Q (second i) (fifth i) := by
  rw [split_second d.good ht]
  obtain ⟨h₁,h₂⟩ := d.toFace.front.front_steps d.good ht
  obtain ⟨h₃,h₄⟩ := d.mid₂.front_steps d.good ht
  obtain ⟨h₅,h₆⟩ := d.toFace.rear₂.back_steps d.good ht
  have ht' := bankAngle_pos d.good ht.1 (show LowRadial.tilt Q (second i) i ≤ 0 by
    rw [tilt_after (by decide) d.left];linarith [pi_pos])
  constructor
  · linarith [d.toFace.front.front.1,d.mid₂.front.1,d.mid₂.1]
  linarith [step_right d.toFace ht]

theorem middle_right (ht : t ∈ core) :
    -1 + reach Q (third i) (fifth i) ≤ totalAngle Q (third i) t ∧
      totalAngle Q (third i) t ≤ 2 := by
  rw [totalAngle,cyclic_five _ i,bank_self d.good (third i) ht]
  obtain ⟨h₁,h₂⟩ := d.toFace.front₁.back_steps d.good ht
  obtain ⟨h₃,h₄⟩ := d.toFace.front.back_steps d.good ht
  obtain ⟨h₅,h₆⟩ := d.tail.front_steps d.good ht
  have ht' := bankAngle_neg d.good ht.1 (show 0 ≤ LowRadial.tilt Q (third i) (fourth i) by
    rw [tilt_before (by decide) d.right];positivity)
  constructor
  · linarith [step_left d.later ht]
  linarith [d.toFace.front₁.back.2,d.toFace.front.back.2,d.toFace.front.1]

theorem tight_middle {a b : ℝ}
    (ha : Rotation Q (second i) a) (hb : Rotation Q (third i) b) :
    -4 < b-a ∧ b-a < 4 := by
  have he : b-a ≤ 4-2*opening Q (second i) := by
    apply hb.bound ha
    intro s hs t ht
    rw [totalAngle,cyclic_five _ i,bank_self d.good (third i) hs]
    linarith [(d.middle_left ht).1,
      (d.toFace.front₁.back_steps d.good hs).2,(d.toFace.front.back_steps d.good hs).2,
      (d.tail.front_steps d.good hs).2,d.toFace.front₁.back.2,d.toFace.front.back.2,
      (bankAngle_neg d.good hs.1 (show 0 ≤ LowRadial.tilt Q (third i) (fourth i) by
        rw [tilt_before (by decide) d.right];positivity)).2]
  have hh : a-b ≤ 2 + reach Q (second i) (fifth i) - reach Q (third i) (fifth i) := by
    apply ha.bound hb
    intro s hs t ht
    linarith [(d.middle_left hs).2,(d.middle_right ht).1]
  constructor <;>
    linarith [d.toFace.rear₂.back.2,d.toFace.rear₂.1,d.tail.front.1,d.tail.1,d.toFace.front.1]

end TwoFaces

end Broken
end HeunSpectralTrees.LowContact.Motion
