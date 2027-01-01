module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c6063022c6263110c686b4263506b435a135c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e63110c606302631063031a1318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLUULUU row1_ULUUUULUUUULULULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263116d70638117131883818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263116c626311638131c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLUULLU row1_ULUUUULUUUULULULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULLLUULU row1_ULUUUULUUUULULULLLUULL

end HeunSpectralTrees.Finite.High.Generated
