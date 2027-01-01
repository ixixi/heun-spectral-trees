module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0e602c62710713814e270738163131883189c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634e2702c7a710631318814c4622631388171b18d31a839c1c4e0ca6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUULLLUUUU row1_ULUUUULULUULUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173086c6171388730b189c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e2710e271631318884e716313888631388b1c698c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUULLLUULU row1_ULUUUULULUULUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULLLUUU row1_ULUUUULULUULUULLLUUL

end HeunSpectralTrees.Finite.High.Generated
