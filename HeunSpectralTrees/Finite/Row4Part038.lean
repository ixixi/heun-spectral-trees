module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4d6a6d6a6b532c636b590d470b437303189a19631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616d630b4c61630b70b185a2d6a71b8d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULUULUU row4_UULUUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULLUU : Verified 4 ⟨⟨1012695312,1029296875⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0d7102e63106b18816d686b18436b18831858c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULLUL : Verified 4 ⟨⟨996093750,1012695312⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c2c607414c616342631a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLULUULLUU row4_UULUUULLULUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c684e371871b8c22e16358630b1ac2635b1c2c31ad8e16110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULUULLU row4_UULUUULLULUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULLULUULU row4_UULUUULLULUULL

end HeunSpectralTrees.Finite.High.Generated
