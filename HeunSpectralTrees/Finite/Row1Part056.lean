module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULUUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e04e063026c62638132c686b1427031a116b14358c2131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULUUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132e063027031a13638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUULUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUUULUUULU row1_ULUUUULUUUULULUUULUUULL

end HeunSpectralTrees.Finite.High.Generated
