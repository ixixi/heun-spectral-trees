module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee0e702c6371971bc84e6163087b8b9c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2e610c617b884c56308630b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUULLLUU row1_ULUUUULUUULLUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6163084d62862b18c22c616308738b9842631b18431818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUULLLU row1_ULUUUULUUULLUUUULLLL

end HeunSpectralTrees.Finite.High.Generated
