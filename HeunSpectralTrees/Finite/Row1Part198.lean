module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ad0c617086c6168630b18434d68630b143630b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e37190e37962b18584c617bc87b8b8dc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULUUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLULUUULULU row1_ULUUUULUUULLULUUULULL

end HeunSpectralTrees.Finite.High.Generated
