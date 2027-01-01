module

public import HeunSpectralTrees.LowContact.LiftIncrement

@[expose] public section

/-! # Positions of two disjoint contacting pairs -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

variable {Q : Pole → ℂ} {i : Pole}

structure TwoFaces (Q : Pole → ℂ) (i : Pole)  : Prop extends Face Q i where
  right : LowRadial.gap Q (third i) = 0

namespace TwoFaces
variable (d : TwoFaces Q i)
include d

theorem later : Face Q (third i) := ⟨d.good,d.gap,d.prescribed,d.right⟩

theorem span : frontSpan Q i = opening Q (second i) := by
  have he : opening Q (third i) = 0 := by rw [opening,d.right,zero_div]
  rw [frontSpan,he,add_zero]

theorem small : opening Q (second i) < 1/2 := by
  rcases le_total (cutRate Q i) 1 with ht|ht
  · linarith [d.toFace.force_rear ht,d.toFace.rear.1,d.toFace.span_sum,d.span,d.toFace.front.2.1]
  linarith [d.toFace.force_front ht,d.span]

theorem outer : Ahead Q (fourth i) (fifth i) (opening Q (fourth i)) := d.later.front

theorem mid₁ : Ahead Q i (fourth i) (opening Q (second i)) :=
  d.toFace.front₁.extra d.right (by clear d;revert i;decide)

theorem mid₂ : Ahead Q (second i) (fourth i) (opening Q (second i)) :=
  d.toFace.front.extra d.right (by clear d;revert i;decide)

theorem tail : Ahead Q (third i) (fifth i) (opening Q (fourth i)) := d.later.front₁

theorem cyclic :
    opening Q (second i) + opening Q (fourth i) + opening Q (fifth i) = 2 := by
  have he := d.toFace.opening_sum
  rw [show opening Q (third i) = 0 by rw [opening,d.right,zero_div],add_zero] at he
  exact he

end TwoFaces

end Broken
end HeunSpectralTrees.LowContact.Motion
