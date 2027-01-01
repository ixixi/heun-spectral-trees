module

public import HeunSpectralTrees.LowContact.OffOrder

@[expose] public section

/-! # Cyclic parameters of a first tie -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
abbrev Pole := Fin (4+1)
abbrev second (i : Pole) := i+1
abbrev third (i : Pole) := i+1+1
abbrev fourth (i : Pole) := i+1+1+1
abbrev fifth (i : Pole) := i+1+1+1+1

structure Face (Q : Pole → ℂ) (i : Pole) : Prop where
  good : Good Q
  gap : ∀ j, LowRadial.gap Q j < π
  prescribed : Prescribed none Q
  left : LowRadial.gap Q i = 0

def opening (Q : Pole → ℂ) (i : Pole) := LowRadial.gap Q i / π

variable {Q : Pole → ℂ} {i j : Pole} {a : ℝ}

theorem wrap (i : Pole) : fifth i + 1 = i := by revert i;decide

theorem Ahead.across (ha : Ahead Q i j a) (h : LowRadial.gap Q i = 0)
    (hj : j ≠ i+1) : Ahead Q (i+1) j a :=
  ⟨ha.1,ha.2.1,(tilt_away h ha.ne.symm hj).symm.trans ha.2.2⟩

theorem Ahead.before (ha : Ahead Q (i+1) j a) (h : LowRadial.gap Q i = 0)
    (hj : j ≠ i) : Ahead Q i j a :=
  ⟨ha.1,ha.2.1,(tilt_away h hj ha.ne.symm).trans ha.2.2⟩

theorem Ahead.extra (ha : Ahead Q i j a) (h : LowRadial.gap Q j = 0)
    (hi : i ≠ j+1) : Ahead Q i (j+1) a := by
  refine ⟨ha.1,ha.2.1,?_⟩
  rw [tilt_opposite _ hi,← tilt_away h ha.ne hi,← tilt_opposite Q ha.ne,ha.2.2]

namespace Face
variable (d : Face Q i)
include d

theorem adjacent (j : Pole) (ha : 0 < LowRadial.gap Q j) :
    Ahead Q j (j+1) (opening Q j) := by
  exact ⟨div_pos ha pi_pos,(div_lt_one pi_pos).mpr (d.gap j),by
    rw [opening,mul_div_cancel₀ _ pi_pos.ne',tilt_next_gap (by decide)]⟩

theorem front : Ahead Q (second i) (third i) (opening Q (second i)) :=
  d.adjacent (second i) (lt_of_le_of_ne (d.good.bounds _).1
    (no_initial_triple d.good d.gap d.prescribed d.left).symm)

theorem rear : Ahead Q (fifth i) i (opening Q (fifth i)) := by
  have ha : 0 < LowRadial.gap Q (fifth i) := by
    refine lt_of_le_of_ne (d.good.bounds _).1 ?_
    intro h
    exact no_initial_triple d.good d.gap d.prescribed h.symm (by rw [wrap,d.left])
  have hh := d.adjacent (fifth i) ha
  rwa [wrap] at hh

theorem front₁ : Ahead Q i (third i) (opening Q (second i)) :=
  d.front.before d.left (by clear d; revert i;decide)

theorem rear₂ : Ahead Q (fifth i) (second i) (opening Q (fifth i)) :=
  d.rear.extra d.left (by clear d; revert i;decide)

theorem opening_sum :
    opening Q (second i) + opening Q (third i) + opening Q (fourth i) + opening Q (fifth i) = 2 := by
  have he := gap_sum Q
  rw [cyclic_five _ i,d.left] at he
  simp only [opening,← add_div,div_eq_iff pi_pos.ne',second,third,fourth,fifth]
  linarith

end Face

end Broken
end HeunSpectralTrees.LowContact.Motion
