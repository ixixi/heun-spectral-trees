module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c6863426d6a6b18506b18531858c2830)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e04e063026c686342634358c2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨128906250,132812500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULUULUUUU row1_ULUUUULUUUULLLUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨128906250,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c702630318130c627031813631318831a9ad4184)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨128906250,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULUULUUU row1_ULUUUULUUUULLLUULUULUUL

end HeunSpectralTrees.Finite.High.Generated
