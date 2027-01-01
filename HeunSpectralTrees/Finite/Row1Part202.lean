module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2d0c61686c6168630b8434c6168730b1843630b84389c458c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae16e1630b0d630b70b18584e3719630b1858630b185b185ce2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUULLLUU row1_ULUUUULUUULLULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d606e16b034d6070b436b03185a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c6363584c617308630b5c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUULLLLU row1_ULUUUULUUULLULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULUULLLU row1_ULUUUULUUULLULUULLLL

end HeunSpectralTrees.Finite.High.Generated
