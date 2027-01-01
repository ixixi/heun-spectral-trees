module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e063026c636381a2c626231813638131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634e3631a2c636319631b1c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULLUUUU row1_ULUUUULLUULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c79638ca0e631371b8d17388b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULLUUU row1_ULUUUULLUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110f71a638d1631b18d38d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c6263110c626311638d31c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULLULU row1_ULUUUULLUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULLUU row1_ULUUUULLUULUULLUL

end HeunSpectralTrees.Finite.High.Generated
