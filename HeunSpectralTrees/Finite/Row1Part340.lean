module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d706d710630b8434c686b1436b1843158c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6b0d686b1434e0630363431a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULUUULUU row1_ULUUUULLUULUULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063434c636381a2c630363035a1a7031a1b1a1ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULUUULU row1_ULUUUULLUULUULUUULL

end HeunSpectralTrees.Finite.High.Generated
