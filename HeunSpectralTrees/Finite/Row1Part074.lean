module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨136718750,140625000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6171b884c6171b887b0b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULLUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,136718750⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f790f7971b8c84f71631b8c871bcb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULLU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLUUULLUU row1_ULUUUULUUUULULUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULLL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084c56308630bd8426c686b1426b14358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLUUULLU row1_ULUUUULUUUULULUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
