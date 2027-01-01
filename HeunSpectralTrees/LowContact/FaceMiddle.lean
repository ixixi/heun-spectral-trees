module

public import HeunSpectralTrees.LowContact.FaceAngles

@[expose] public section

/-! # The angular position of the middle remaining pole -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole}

def frontSpan (Q : Pole → ℂ) (i : Pole) := opening Q (second i) + opening Q (third i)
def rearSpan (Q : Pole → ℂ) (i : Pole) := opening Q (fifth i) + opening Q (fourth i)

theorem two_gaps (Q : Pole → ℂ) (j : Pole) :
    LowRadial.tilt Q j (j+1+1) =
      (π-(LowRadial.gap Q j+LowRadial.gap Q (j+1)))/2 := by
  have he : ∀ j : Pole, j < j+1+1 ↔ j ≠ Fin.last 4 ∧ j+1 ≠ Fin.last 4 := by decide
  have hh : ∀ j : Pole, j=Fin.last 4 → j+1 ≠ Fin.last 4 := by decide
  simp only [LowRadial.tilt,LowRadial.gap,he]
  split_ifs <;> first | solve | ring | grind

namespace Face
variable (d : Face Q i)
include d

theorem span_sum : frontSpan Q i + rearSpan Q i = 2 := by
  rw [frontSpan,rearSpan]; linarith [d.opening_sum]

theorem front_pos : 0 < frontSpan Q i :=
  add_pos_of_pos_of_nonneg d.front.1 (div_nonneg (d.good.bounds _).1 pi_pos.le)

theorem rear_pos : 0 < rearSpan Q i :=
  add_pos_of_pos_of_nonneg d.rear.1 (div_nonneg (d.good.bounds _).1 pi_pos.le)

omit d in
theorem mid_right (Q : Pole → ℂ) (i : Pole) :
    LowRadial.tilt Q (second i) (fourth i) = (π-π*frontSpan Q i)/2 := by
  rw [frontSpan,opening,opening,← add_div,mul_div_cancel₀ _ pi_pos.ne']
  exact two_gaps Q (second i)

theorem mid_left : LowRadial.tilt Q i (fourth i) = (π-π*frontSpan Q i)/2 :=
  (tilt_away (l := fourth i) d.left (by clear d;revert i;decide)
    (by clear d;revert i;decide)).trans (mid_right Q i)

theorem front_mid (hf : frontSpan Q i < 1) :
    Ahead Q i (fourth i) (frontSpan Q i) ∧ Ahead Q (second i) (fourth i) (frontSpan Q i) :=
  ⟨⟨d.front_pos,hf,d.mid_left⟩,⟨d.front_pos,hf,mid_right (Q := Q) (i := i)⟩⟩

theorem back_mid (hf : rearSpan Q i < 1) :
    Ahead Q (fourth i) i (rearSpan Q i) ∧ Ahead Q (fourth i) (second i) (rearSpan Q i) := by
  have he : Ahead Q (fourth i) i (rearSpan Q i) := by
    refine ⟨d.rear_pos,hf,?_⟩
    rw [tilt_opposite Q (by clear d hf;revert i;decide : fourth i ≠ i),d.mid_left]
    linarith [congrArg (π * ·) d.span_sum]
  exact ⟨he,he.extra d.left (by clear d hf he;revert i;decide)⟩

end Face

end Broken
end HeunSpectralTrees.LowContact.Motion
