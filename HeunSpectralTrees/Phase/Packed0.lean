module
public import HeunSpectralTrees.Phase.Packed

/-! Verification of the coefficient rows, part 1. -/

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 4000000 in
theorem block0 : block 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block25 : block 25 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block50 : block 50 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block75 : block 75 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block100 : block 100 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block125 : block 125 = true := by decide +kernel

theorem range0 {i : ℕ} (hl : 0 ≤ i) (hu : i < 150) : correct i = true := by
  by_cases h0 : i < 25
  · exact correct_of_block block0 (by omega) h0
  by_cases h25 : i < 50
  · exact correct_of_block block25 (by omega) h25
  by_cases h50 : i < 75
  · exact correct_of_block block50 (by omega) h50
  by_cases h75 : i < 100
  · exact correct_of_block block75 (by omega) h75
  by_cases h100 : i < 125
  · exact correct_of_block block100 (by omega) h100
  exact correct_of_block block125 (by omega) hu

end HeunSpectralTrees.Phase.Grid
