module

public import HeunSpectralTrees.Selection.GlueConstants

/-!
# Closed half-strip parameters and the common developed model
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open scoped ComplexConjugate Real

def upperStrip (k : ℕ) (r : ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ w.im < r*π/k ∧ w.im*Real.cos (π/k) < w.re*Real.sin (π/k)}

def modelHalf (k : ℕ) (L : ℝ) (i : Bool) : Set ℂ :=
  if i then conj '' upperStrip k (L*k/(2*π)) else upperStrip k (L*k/(2*π))

def modelSide (k : ℕ) (L : ℝ) (i : Bool) : Set ℂ :=
  closure (modelHalf k L i) ∩ {w | w.im ≠ 0}

def modelMap (k : ℕ) (L : ℝ) (i : Bool) (w : ℂ) : ℂ :=
  (1 - w / bothTips k L i) ^ (↑((k:ℝ)/(k-1:ℝ)):ℂ)

end HeunSpectralTrees.Selection
