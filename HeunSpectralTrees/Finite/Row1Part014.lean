module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULULLU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac68614c5630bb80a0c6a6350632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLUU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2e16c686370b1843194e170b6b431b1858c218ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLULU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c604c7b8c22c630263d318e816c6b426318d8c611635a1318e98c740b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLULL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18c63434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLUL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULULLLULU row1_UULULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULULLLUU row1_UULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLLU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c634c6863432f7b18c27181318c0990d708630319630b18431a1c0c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLLL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18e10e17086)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULLLL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_UULULLLLU row1_UULULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULULLL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULULLLU row1_UULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULULL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_UULULLU row1_UULULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUUU : Verified 1 ⟨⟨729166666,875000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e04c6c7022e076b431a6381390e2617130b82)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
