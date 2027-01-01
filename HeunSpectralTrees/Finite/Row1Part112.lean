module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0c686b422d71a631b18d06b143158c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUULUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c604e07022c68634263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULLLUUULUU row1_ULUUUULUUUULULULLLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c622e06302638116c606302703181163435c2131a18d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLUUULU row1_ULUUUULUUUULULULLLUUULL

end HeunSpectralTrees.Finite.High.Generated
