module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLUUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨128906250,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c617bc84c617bc87b0b8dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLUUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,128906250⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c617bc84c617bc87bcb18dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLLLLUUUU row1_ULUUUULUUUULULUULLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLUUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63084d630862b18426c686b1426b184358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLLLLUUU row1_ULUUUULUUUULULUULLLLLUUL

end HeunSpectralTrees.Finite.High.Generated
