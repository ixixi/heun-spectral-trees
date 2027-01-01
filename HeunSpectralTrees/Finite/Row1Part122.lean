module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e20c6263106f631a7bd02c70263106313188163181318a831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e0e602c627073816c62631063138163131883189c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUULULUU row1_ULUUUULUUUULULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f631a63d10f71a63d1631b18d38d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c7a63110c7a631171b18d39c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUULULLU row1_ULUUUULUUUULULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLUULULU row1_ULUUUULUUUULULLUULULL

end HeunSpectralTrees.Finite.High.Generated
