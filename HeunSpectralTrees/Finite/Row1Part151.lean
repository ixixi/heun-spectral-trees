module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUUULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e6c632c626313738990e263137389963131c09b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e71363990c7363196313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULUUULU row1_ULUUUULUUUULLLUULUUULL

end HeunSpectralTrees.Finite.High.Generated
