module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLUU : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c6c76b84c686384263132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULU : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec6a0e163713582c701631318c86380b85b818c058c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULLUU : Verified 1 ⟨⟨729166666,802083333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae10e163084c6273816c630163031d8e0a63131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULLUL : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c614c7016c61630a703188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULLU : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULLUULLULLUU row1_UULLUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULLL : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1f4c631a0f027136318531c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLULL : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row1_UULLUULLULLU row1_UULLUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLUL : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULLULU row1_UULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLU : Verified 1 ⟨⟨729166666,802083333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULLUU row1_UULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLLU : Verified 1 ⟨⟨729166666,802083333⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1d0c6163084c708630b5c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLLL : Verified 1 ⟨⟨729166666,802083333⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ec630c71063432c6170b70388b1858703188b185b1898c60458e02c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULLL : Verified 1 ⟨⟨729166666,802083333⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULLLU row1_UULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULL : Verified 1 ⟨⟨729166666,802083333⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULLUULLU row1_UULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLULU : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18ac630a0d7502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLULLU : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e14d63b18ca0c76380b5a70b5b818d8f0c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLULLL : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c7032c6b631b18c86318cb18f05b1e18f78458d0c763182c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLULL : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLULLU row1_UULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUL : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_UULLULU row1_UULLULL

end HeunSpectralTrees.Finite.High.Generated
