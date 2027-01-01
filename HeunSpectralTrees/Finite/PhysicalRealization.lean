module

public import HeunSpectralTrees.Selection.GlueOneSector
public import HeunSpectralTrees.LowRadial.PhysicalAxis

@[expose] public section

/-! # Simultaneous realization of the sectors of an ordered fan -/

namespace HeunSpectralTrees.Finite

open LowRadial Selection Set

variable {k : ℕ} {X : Fin (k+1) → ℂ} {Γ : Fin (k+1) → ℝ → ℂ}

theorem Fan.physical (h : Fan X Γ) : ∃ d : Cycle Γ, PhysicalEquation X d := by
  choose d hd using fun i => (h.adjacent i).physical_sector
  refine ⟨d,fun i => ?_,fun i => (hd i).2.1⟩
  change (d i).A ((↑(1:ℝ):ℂ)*sectorTip k (widths Γ i)) ∈ range X
  rw [Complex.ofReal_one,one_mul]
  exact (hd i).1

end HeunSpectralTrees.Finite
