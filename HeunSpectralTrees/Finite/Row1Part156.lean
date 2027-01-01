module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c62638132e0630263031a1370318131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c702703181363131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULULLUUU row1_ULUUUULUUUULLLUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626e7132c626313631318990c6263136313189963131c09b1898e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULULLUU row1_ULUUUULUUUULLLUULULLUL

end HeunSpectralTrees.Finite.High.Generated
