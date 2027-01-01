module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # The Cauchy transform of length along the axes -/

namespace HeunSpectralTrees.LowRadial
open Set MeasureTheory
noncomputable section

variable {k : ℕ}

def axisField (ℓ : Fin (k+1) → ℝ) (γ : Fin (k+1) → ℝ → ℂ) (z : ℂ) :=
  ∑ j, (ℓ j:ℂ) * (∫ s in Ioo (0:ℝ) 1, (z - γ j s)⁻¹)

end
end HeunSpectralTrees.LowRadial
