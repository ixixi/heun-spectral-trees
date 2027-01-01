module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULU : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c7639631b1c84c76b18630b1b185ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULLUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604e063422e263116e06342631bde116313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULLUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c7022e063016c63026318116313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULLU : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULLUULULLUU row1_UULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULLL : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2d6ea630b0c70a631850630b1c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULULL : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULLUULULLU row1_UULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULULU row1_UULLUULULL

end HeunSpectralTrees.Finite.High.Generated
