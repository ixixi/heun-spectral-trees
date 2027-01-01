module

public import HeunSpectralTrees.Finite.LowRays
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The traces of the upper half-plane differential -/

namespace HeunSpectralTrees.LowRadial
open MeasureTheory Set HeunSpectralTrees.Finite.Low
noncomputable section

variable {k : ℕ}

def axisDensity (X : Fin (k+1) → ℝ) (x : ℝ) :=
  |x| ^ ((k:ℝ)⁻¹-1) * ∏ j, |1-x/X j| ^ (-((k:ℝ)⁻¹))

def positiveCount (X : Fin (k+1) → ℝ) (t : ℝ) :=
  (Finset.univ.filter fun j => 0 < X j ∧ X j < t).card

def negativeCount (X : Fin (k+1) → ℝ) (t : ℝ) :=
  (Finset.univ.filter fun j => X j < 0 ∧ -X j < t).card

def AxisIdentity (X : Fin (k+1) → ℝ) :=
  (∫ t in Ioi (0:ℝ), phase k (positiveCount X t) * axisDensity X t) =
    ∫ t in Ioi (0:ℝ), phase k (1 - (negativeCount X t:ℤ)) * axisDensity X (-t)

def AxisData (X : Fin (k+1) → ℝ) :=
  Integrable (axisDensity X) ∧ AxisIdentity X

end
end HeunSpectralTrees.LowRadial
