module

public import HeunSpectralTrees.LowContact.EntryLift
public import HeunSpectralTrees.LowContact.TwoContact
public import HeunSpectralTrees.Finite.LowEntrance

@[expose] public section

/-! # From an initial contact to the actual zero-gap lift equations -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low Finite.Low.Five
variable {b : Bool} {i j : Pole} {q : Pole → ℂ}

theorem actual_zero (h : Good q) (hl : ∀ j, LowRadial.gap q j < π)
    (hz : LowRadial.gap q i=0) (hn : Nearer b q i) (hp : Prescribed none q) :
    ZeroGap b i (swapLog q i) ∧ Prescribed (some (b,i)) (swapLog q i) := by
  have hh := (single_four q h hl hp i hz).2
  have hs := Finite.Low.Five.entrance q i b h hl hz hn hp hh
  refine ⟨⟨good_swap h hz, fun j => by rw [gap_at_contact hz]; exact hl j,
    by rw [gap_at_contact hz,hz], (nearer_iff b hz).mp hn,?_,?_⟩,?_⟩
  · simpa only [limitSum,Five.width,gap_at_contact hz] using hs
  · have hne : ∀ (b : Bool) (i : Pole), edge b i 1 ≠ i := by decide +kernel
    rw [Five.width,gap_at_contact hz]
    exact div_pos (hh _ (hne b i)) pi_pos
  unfold Prescribed at hp ⊢
  cases b
  · simpa only [Acts,← weight_right (by decide) h hz hn] using hp
  simpa only [Acts,← weight_left (by decide) h hz hn] using hp

theorem original_identities (h : Good q) (hl : ∀ j, LowRadial.gap q j < π)
    (hz : LowRadial.gap q i=0) (hn : Nearer b q i) (hp : Prescribed none q) :
    ∃ z : ZeroGap b i (swapLog q i), fourLifts z.frame (value b i (swapLog q i)) := by
  obtain ⟨z,ht⟩ := actual_zero h hl hz hn hp
  exact ⟨z,z.identities ht⟩

end Broken
end HeunSpectralTrees.LowContact.Motion
