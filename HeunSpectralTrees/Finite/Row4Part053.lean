module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c562a0c6263102c61630a6b506b5318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c5630a0e263102c562a630b185063135a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLUUUUUUU row4_UULUULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad4d6a0c6263102d6a6310631318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d62a0e263102d6a62b150631318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row4_UULUULLUUUUULU row4_UULUULLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUULLUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULUULLUUUUUU row4_UULUULLUUUUUL

end HeunSpectralTrees.Finite.High.Generated
