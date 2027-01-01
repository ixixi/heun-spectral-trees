module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLUULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6b0c6b6b584c6b6b5a0c56308630b5842631b5ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLUULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae30c6363184c63631a0d6862b142631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLLUULUU row1_ULUUUULUUUULULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d684d71a0c6063426b18d02d6862b1842630b18d063435a1318d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLLUULU row1_ULUUUULUUUULULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
