module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e271363990e71363196313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e7363190c7363196313189b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUUUUUUUU row1_ULUUUULUUUULLLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f710f71631b8c84e61631b8871b8b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUUUUUUU row1_ULUUUULUUUULLLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
