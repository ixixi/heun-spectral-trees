module
public import HeunSpectralTrees.Phase.Packed

/-! Verification of the coefficient rows, part 4. -/

public section
namespace HeunSpectralTrees.Phase.Grid

set_option maxHeartbeats 4000000 in
theorem block450 : block 450 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block475 : block 475 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block500 : block 500 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block525 : block 525 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block550 : block 550 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block575 : block 575 = true := by decide +kernel

theorem range3 {i : ℕ} (hl : 450 ≤ i) (hu : i < 600) : correct i = true := by
  by_cases h450 : i < 475
  · exact correct_of_block block450 (by omega) h450
  by_cases h475 : i < 500
  · exact correct_of_block block475 (by omega) h475
  by_cases h500 : i < 525
  · exact correct_of_block block500 (by omega) h500
  by_cases h525 : i < 550
  · exact correct_of_block block525 (by omega) h525
  by_cases h550 : i < 575
  · exact correct_of_block block550 (by omega) h550
  exact correct_of_block block575 (by omega) hu

end HeunSpectralTrees.Phase.Grid
