module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULLUU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c70270318136381381c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULLUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c626e263132c626313631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULLU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULUULLUU row1_ULUUUULUUUULLLUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26c732c62631371318990e63137318996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULUULLU row1_ULUUUULUUUULLLUULUULLL

end HeunSpectralTrees.Finite.High.Generated
