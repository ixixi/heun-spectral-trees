module

public import HeunSpectralTrees.LowContact.TwoSteps

@[expose] public section

/-! # Strict individual bounds on the middle phases of two tied pairs -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole} {a b : ℝ}

theorem TwoFaces.middle_open (d : TwoFaces Q i)
    (ha : Rotation Q (second i) a) (hb : Rotation Q (third i) b) :
    a ∈ Ioo (-2:ℝ) 2 ∧ b ∈ Ioo (-2:ℝ) 2 := by
  have h₁ : -2 + 2*opening Q (second i) ≤ a := by
    apply ha.values.lower
    rintro _ ⟨t,ht,rfl⟩
    rw [split_second d.good ht]
    have hp := bankAngle_pos d.good ht.1 (show LowRadial.tilt Q (second i) i ≤ 0 by
      rw [tilt_after (by decide) d.left];linarith [pi_pos])
    linarith [(d.toFace.front.front_steps d.good ht).1,(d.mid₂.front_steps d.good ht).1,
      (d.toFace.rear₂.back_steps d.good ht).1,d.toFace.front.front.1,d.mid₂.front.1]
  have h₂ : a ≤ 1 + reach Q (second i) (fifth i) := by
    apply ha.values.upper
    rintro _ ⟨t,ht,rfl⟩
    exact (d.middle_left ht).2
  have h₃ : -1 + reach Q (third i) (fifth i) ≤ b := by
    apply hb.values.lower
    rintro _ ⟨t,ht,rfl⟩
    exact (d.middle_right ht).1
  have h₄ : b ≤ 2-2*opening Q (second i) := by
    apply hb.values.upper
    rintro _ ⟨s,hs,rfl⟩
    rw [totalAngle,cyclic_five _ i,bank_self d.good (third i) hs]
    linarith [(d.toFace.front₁.back_steps d.good hs).2,(d.toFace.front.back_steps d.good hs).2,
      (d.tail.front_steps d.good hs).2,d.toFace.front₁.back.2,d.toFace.front.back.2,
      (bankAngle_neg d.good hs.1 (show 0 ≤ LowRadial.tilt Q (third i) (fourth i) by
        rw [tilt_before (by decide) d.right];positivity)).2]
  constructor <;> constructor <;>
    linarith [d.toFace.rear₂.back.2,d.toFace.rear₂.1,d.tail.front.1,d.tail.1,d.toFace.front.1]

end Broken
end HeunSpectralTrees.LowContact.Motion
