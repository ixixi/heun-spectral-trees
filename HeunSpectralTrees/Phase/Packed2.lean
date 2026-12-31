module
public import HeunSpectralTrees.Phase.Packed

/-! Verification of the coefficient rows, part 3. -/

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 4000000 in
theorem block300 : block 300 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block325 : block 325 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block350 : block 350 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block375 : block 375 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block400 : block 400 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block425 : block 425 = true := by decide +kernel

theorem range2 {i : ℕ} (hl : 300 ≤ i) (hu : i < 450) : correct i = true := by
  by_cases h300 : i < 325
  · exact correct_of_block block300 (by omega) h300
  by_cases h325 : i < 350
  · exact correct_of_block block325 (by omega) h325
  by_cases h350 : i < 375
  · exact correct_of_block block350 (by omega) h350
  by_cases h375 : i < 400
  · exact correct_of_block block375 (by omega) h375
  by_cases h400 : i < 425
  · exact correct_of_block block400 (by omega) h400
  exact correct_of_block block425 (by omega) hu

end HeunSpectralTrees.Phase.Grid
