module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116c702631163031a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e2c627116c62631163813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLUULUUU row1_ULUUUULUUULLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e06302638116e07026381163431a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263116c6263117031813818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLUULULU row1_ULUUUULUUULLLUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLUULUU row1_ULUUUULUUULLLUULUL

end HeunSpectralTrees.Finite.High.Generated
