module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c606b434c463036303181a2d686b436b4315a1a6303181b581ad0d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630c6363184d787b18c22c636358631b5ac27b18c318d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUULUUU row1_ULUUUULUUULLUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c463034c63631a2c60630b6303185a631b118c0d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d7184c6063422d7187b18c263435e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUULULU row1_ULUUUULUUULLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUUUULUU row1_ULUUUULUUULLUUUULUL

end HeunSpectralTrees.Finite.High.Generated
