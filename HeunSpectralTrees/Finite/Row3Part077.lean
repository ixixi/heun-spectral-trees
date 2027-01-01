module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e14c7022c6263110c61630263107b185318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c7182c630263106318c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULUULUUUUUU row3_UULLUULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634c620c626b8536b982c616b43718631385c29b1cc14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULUULUUUUU row3_UULLUULUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c610e36173c86c626311631888631381c0cb98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c63132c7190e363189978c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULUULUUULU row3_UULLUULUULUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULUULUUUU row3_UULLUULUULUUUL

end HeunSpectralTrees.Finite.High.Generated
