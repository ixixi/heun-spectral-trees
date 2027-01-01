module

public import HeunSpectralTrees.Finite.LowExit
public import HeunSpectralTrees.Finite.HighOrientation

@[expose] public section

/-! # Clockwise orientation for every admissible order -/

namespace HeunSpectralTrees.Finite

theorem full_orientation {k : ℕ} (hk : 3 ≤ k) : Transfer.FullOrientation k := by
  by_cases hl : 5 ≤ k
  · exact high_orientation hl
  exact low_orientation (by omega)

end HeunSpectralTrees.Finite
