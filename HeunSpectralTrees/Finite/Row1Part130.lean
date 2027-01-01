module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLUUULUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨843750000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c63631a2e0630263031a13638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLUUULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,843750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634c7a2c6263813631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLUUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULLLLUUULUU row1_ULUUUULUUUULULLLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLUUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f4c622c63631a7b18d10c63631a7b8d163131c09b18d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLLUUULU row1_ULUUUULUUUULULLLLUUULL

end HeunSpectralTrees.Finite.High.Generated
