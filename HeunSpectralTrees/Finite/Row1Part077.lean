module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d6b4d630b630b185a0c616b587b0b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c6b6b5a0c56308630b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLUULLUUU row1_ULUUUULUUUULULUULLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63184c686b1422d6308630b1ac26b14358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLUULLUU row1_ULUUUULUUUULULUULLUULLUL

end HeunSpectralTrees.Finite.High.Generated
