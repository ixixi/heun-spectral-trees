module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e0e702c6270713816c627063138816381318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602e6063016e60630163138389c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLLLUUUU row1_ULUUUULUUUULULLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f71a63d10c7a63116313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e2c6263110c636319639b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLLLUULU row1_ULUUUULUUUULULLLLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLLLLUUU row1_ULUUUULUUUULULLLLLUUL

end HeunSpectralTrees.Finite.High.Generated
