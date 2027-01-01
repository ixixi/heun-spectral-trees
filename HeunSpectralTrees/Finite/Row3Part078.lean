module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2c6063194e63106b159738c31ad8d60a0d7bca6b15ba1e58e20e32d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac794e07197031c0ca0d635a635b185d0c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULUULUULU row3_UULLUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef0c602e371a63106389b5cc14f617030b8185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae10e279638c84c6363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULUULULUU row3_UULLUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e84f1a2d638d842718d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULLUULUULULU row3_UULLUULUULULL

end HeunSpectralTrees.Finite.High.Generated
