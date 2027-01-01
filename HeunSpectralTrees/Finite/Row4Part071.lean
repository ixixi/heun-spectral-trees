module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUULUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1af614d62b7830b1c41e5a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac2c6863194e26310703a1970b1ac31adac6260a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUULUULUU row4_UULLUULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac794c6071963031c0ca0c631a635b1858c6c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULUULUULU row4_UULLUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ac71b484c787016385318838d8c60a0e31a62b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e284f1a2d628713cb1e42631b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUULUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULUULULU row4_UULLUULUULULL

end HeunSpectralTrees.Finite.High.Generated
