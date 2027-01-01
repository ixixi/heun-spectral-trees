module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLULUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263116c702631163031a1381c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,906250000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c626e7132c62631163813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLLULUU row1_ULUUUULUUUULULULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c632e71631388b0e61631388b631388b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULLLLULU row1_ULUUUULUUUULULULLLLULL

end HeunSpectralTrees.Finite.High.Generated
