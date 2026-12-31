import HeunSpectralTrees.Finite.LowExit
import HeunSpectralTrees.Finite.HighOrientation

/-! # Clockwise orientation for every admissible order -/

namespace HeunSpectralTrees.Finite

theorem full_orientation {k : ℕ} (hk : 3 ≤ k) : Transfer.FullOrientation k := by
  by_cases hl : 5 ≤ k
  · exact high_orientation hl
  exact low_orientation (by omega)

end HeunSpectralTrees.Finite
