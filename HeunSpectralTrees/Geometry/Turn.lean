module

public import HeunSpectralTrees.Geometry.Count
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Angular displacement along a ray about an omitted point -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter
open scoped Topology

/-- Angular increment in radians. A real lift starts at time zero,
so the center must be disjoint from the whole ray. -/
def RayTurn (γ : ℝ → ℂ) (ξ : ℂ) (d : ℝ) : Prop :=
  ∃ A : ℝ → ℝ, ContinuousOn A (Ici 0) ∧
    (∀ s ∈ Ici 0, unitDirection (γ s - ξ) = Complex.exp ((A s : ℂ) * Complex.I)) ∧
    Tendsto A atTop (𝓝 (A 0 + d))

end HeunSpectralTrees.Geometry
