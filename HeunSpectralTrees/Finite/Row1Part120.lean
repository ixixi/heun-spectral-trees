module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c2c606216e6063017303180b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0e606c6073032c62607130163134389a0b4c636319630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLUUUUUU row1_ULUUUULUUUULULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4f0e702c606216303180b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602e6063016e60730171303980b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLUUUULU row1_ULUUUULUUUULULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUUUUU row1_ULUUUULUUUULULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
