module
public import HeunSpectralTrees.Phase.Packed

/-! Verification of the coefficient rows, part 2. -/

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 4000000 in
theorem block150 : block 150 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block175 : block 175 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block200 : block 200 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block225 : block 225 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block250 : block 250 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block275 : block 275 = true := by decide +kernel

theorem range1 {i : ℕ} (hl : 150 ≤ i) (hu : i < 300) : correct i = true := by
  by_cases h150 : i < 175
  · exact correct_of_block block150 (by omega) h150
  by_cases h175 : i < 200
  · exact correct_of_block block175 (by omega) h175
  by_cases h200 : i < 225
  · exact correct_of_block block200 (by omega) h200
  by_cases h225 : i < 250
  · exact correct_of_block block225 (by omega) h225
  by_cases h250 : i < 275
  · exact correct_of_block block250 (by omega) h250
  exact correct_of_block block275 (by omega) hu

end HeunSpectralTrees.Phase.Grid
