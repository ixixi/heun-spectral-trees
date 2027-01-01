module

public import HeunSpectralTrees.LowContact.TripleChanged

@[expose] public section

/-! # At least one of the two gaps beside the exchanged pair is positive -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Motion
open Real Set MeasureTheory Filter
open scoped Topology
open HeunSpectralTrees.LowRadial

open HeunSpectralTrees
namespace Broken

open Finite.Low Finite.Low.Five
variable {Q : Pole → ℂ} {i : Pole} {b : Bool}

theorem not_both (hQ : Good Q) (hg : ∀ j, LowRadial.gap Q j < π)
    (hp : Prescribed (some (b,i)) Q) :
    0 < width b i Q 0 ∨ 0 < width b i Q 1 := by
  have he (j : Pole) : 0 < width b i Q j ↔ 0 < LowRadial.gap Q (edge b i j) :=
    div_pos_iff_of_pos_right pi_pos
  rw [he,he]
  by_contra! hh
  obtain ⟨ha,hb⟩ := hh
  have h₀ := le_antisymm ha (hQ.bounds _).1
  have h₁ := le_antisymm hb (hQ.bounds _).1
  cases b
  · have hf : ∀ j : Pole, edge false j 0 = j+1+1 ∧ edge false j 1 = j+1 := by decide
    rw [(hf i).1] at h₀
    rw [(hf i).2] at h₁
    exact impossible_backward hQ hg hp h₁ h₀
  have hf : ∀ j : Pole, edge true j 0 + 1 = edge true j 1 ∧
      edge true j 0 + 1 + 1 = j := by decide
  exact impossible_forward (j := edge true i 0) hQ hg (by rw [(hf i).2];exact hp) h₀
    (by rw [(hf i).1];exact h₁)

end Broken
end HeunSpectralTrees.LowContact.Motion
