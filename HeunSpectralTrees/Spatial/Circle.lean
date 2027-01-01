module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-! # Angular Fourier data, indexed with the negative-frequency convention -/

namespace HeunSpectralTrees.Spatial.Circle

open MeasureTheory Real Set

noncomputable section

/-- Square integrability with respect to length on a period. -/
def Regular (f : ℝ → ℂ) := MemLp f 2 (volume.restrict (Ioc 0 (2*π)))

def coeff (f : ℝ → ℂ) (n : ℤ) := ∫ w in (0:ℝ)..1,
  f (2*π*w) * Complex.exp (Complex.I * (n:ℂ) * ((2*π*w : ℝ):ℂ))

end
end HeunSpectralTrees.Spatial.Circle
