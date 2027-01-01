module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c620e2702f71a63d0631318814e7063016313883dc0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e20e2702c7a6310631318814e606301713c39c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUULLUU row1_ULUUUULUUUULULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c563086c617308630bdc434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e7163138884e61713887138b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLUULLLU row1_ULUUUULUUUULULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLUULLU row1_ULUUUULUUUULULLUULLL

end HeunSpectralTrees.Finite.High.Generated
