module

public import Mathlib.Basic.Real.Basic

/-! # Exact scales of the spatial estimates -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Spatial

/-- Upper bounds for one quarter of the spatial integral, before decimal rounding. -/
def rowPrice : Fin 6 → ℝ
  | 0 => 15713673331 / 40000000000
  | 1 => 16897231171 / 40000000000
  | 2 => 18360017370 / 40000000000
  | 3 => 20070210156 / 40000000000
  | 4 => 22614582397 / 40000000000
  | 5 => 36800000000 / 40000000000

end HeunSpectralTrees.Spatial
