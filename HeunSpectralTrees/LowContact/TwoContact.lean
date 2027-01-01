module

public import HeunSpectralTrees.LowContact.TwoSteps

@[expose] public section

/-! # The reciprocal estimate excludes disjoint first contacts -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i j : Pole} {s t : ℝ}

theorem TwoFaces.strict_bound (d : TwoFaces Q i) (hs : s ∈ core) (ht : t ∈ core) :
    totalAngle Q (fourth i) t - totalAngle Q i s ≤ 5-3*opening Q (second i) := by
  rw [split_first d.good hs,totalAngle,cyclic_five _ i,bank_self d.good (fourth i) ht]
  have h₁ := (d.toFace.front₁.front_steps d.good hs).1
  have h₂ := (d.mid₁.front_steps d.good hs).1
  have h₃ := (d.toFace.rear.back_steps d.good hs).1
  have h₄ := (d.mid₁.back_steps d.good ht).2
  have h₅ := (d.mid₂.back_steps d.good ht).2
  have h₆ := (d.outer.front_steps d.good ht).2
  linarith [step_left d.toFace hs,step_right d.later ht,d.mid₁.reciprocity,
    d.toFace.front₁.front.1,d.mid₂.back.2]

theorem TwoFaces.impossible (d : TwoFaces Q i) : False := by
  obtain ⟨a,b,ha,hb,hab⟩ := d.toFace.rotations
  obtain ⟨c,e,hc,he,hce⟩ := d.later.rotations
  obtain ⟨hl,hu⟩ := d.tight_middle hb hc
  have hbc := lift_step (i := second i) d.prescribed hb hc hl hu
    ⟨d.toFace.front.1.le,d.toFace.front.2.1.le⟩
  have het : e-a ≤ 5-3*opening Q (second i) := he.bound ha fun t ht s hs =>
    d.strict_bound hs ht
  linarith [d.small]

theorem single_four : SingleContact 4 := by
  intro q hq hg hp r h
  refine ⟨rfl,fun l hl => lt_of_le_of_ne (hq.bounds l).1 ?_⟩
  intro hz
  have split : ∀ r l : Pole, l ≠ r → l=r+1 ∨ l+1=r ∨ l=third r ∨ r=third l := by decide
  rcases split r l hl with e|e|e|e
  · exact no_initial_triple hq hg hp h (by rw [← e,← hz])
  · exact no_initial_triple hq hg hp hz.symm (by rw [e,h])
  · exact (show TwoFaces q r from ⟨⟨hq,hg,hp,h⟩,by rw [← e,← hz]⟩).impossible
  exact (show TwoFaces q l from ⟨⟨hq,hg,hp,hz.symm⟩,by rw [← e,h]⟩).impossible

end Broken
end HeunSpectralTrees.LowContact.Motion
