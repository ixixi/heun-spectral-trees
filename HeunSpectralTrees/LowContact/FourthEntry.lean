module

public import HeunSpectralTrees.LowContact.FaceStrict

@[expose] public section

/-! # Oriented form of the entry inequalities for order four -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low
variable {Q : Pole → ℂ} {i : Pole}

theorem entry_left (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (hp : Prescribed none Q) (h : LowRadial.gap Q i = 0) (hr : Nearer true Q i) :
    2 * LowRadial.gap Q (i-1) + LowRadial.gap Q (i-2) < π := by
  have d : Face Q i := ⟨hQ,hg,hp,h⟩
  have he := d.force_rear (rate_inside (show (Q i).re < (Q (i+1)).re from hr)).2.le
  have hh : ∀ j : Pole, j-1 = fifth j ∧ j-2 = fourth j := by decide
  rw [(hh i).1,(hh i).2]
  rw [rearSpan,opening,opening,← add_div,← add_div,div_lt_one pi_pos] at he
  linarith

theorem entry_right (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (hp : Prescribed none Q) (h : LowRadial.gap Q i = 0) (hr : Nearer false Q i) :
    2 * LowRadial.gap Q (i+1) + LowRadial.gap Q (i+2) < π := by
  have d : Face Q i := ⟨hQ,hg,hp,h⟩
  have ht : (Q (i+1)).re < (Q i).re := hr
  have he := d.force_front (Real.one_le_exp_iff.mpr (sub_nonneg.mpr ht.le))
  have hh : ∀ j : Pole, j+2 = third j := by decide
  rw [hh i]
  rw [frontSpan,opening,opening,← add_div,← add_div,div_lt_one pi_pos] at he
  linarith

end Broken
end HeunSpectralTrees.LowContact.Motion
