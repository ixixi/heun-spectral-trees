module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨562500000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084d6308630b18422c46b03623581a630b1843181ad0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨500000000,562500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c6063422c63631a6b435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULULLUUU row1_ULUUUULUUULLULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨562500000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084d686b18422c56303623181a630b431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨500000000,562500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604e063022c60631a630318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLULULLULU row1_ULUUUULUUULLULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLULULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLULULLUU row1_ULUUUULUUULLULULLUL

end HeunSpectralTrees.Finite.High.Generated
