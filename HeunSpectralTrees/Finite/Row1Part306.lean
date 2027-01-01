module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2f7194d7197b8ca0c636319631b1c0ca631b18c0cb1cdc0c686506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0f7971b8ca71b8cb8d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUUULLUU row1_ULUUUULLUUUUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c790c61638c84e371971b18c871b18cb8d8e26426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2c610e163084c6173c863cbdc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULLL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUUULLLU row1_ULUUUULLUUUUULUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUUULLU row1_ULUUUULLUUUUULUUULLL

end HeunSpectralTrees.Finite.High.Generated
