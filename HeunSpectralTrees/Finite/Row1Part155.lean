module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ee34c7a2c62631371b18d10c626313713189963813818c09b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622e26313738990e2631363996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULULUUU row1_ULUUUULUUUULLLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2c627190c6379631b18c84e271631318886313188bdc698c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUULULUU row1_ULUUUULUUUULLLUULULUL

end HeunSpectralTrees.Finite.High.Generated
