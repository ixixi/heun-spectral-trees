module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨148437500,156250000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c602e7073014c461630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e0e682c463036313c14c636319631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLUUULUU row1_ULUUUULUUUULULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce0e602c46162310b4e170b630b185a0c606217343180a630b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUUULU row1_ULUUUULUUUULULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2c6263190c627197bd318c84c7a635063131881713189b9c4c39cd8e60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2c62790c6379631b18c84c626310631318c17389b9cc31cd8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLUULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLUULUUU row1_ULUUUULUUUULULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
