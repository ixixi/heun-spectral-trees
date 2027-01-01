module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULLUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c622c6313738990c736399713189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULLUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e22c61630b0e36319630b18584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLULLULLUU row1_ULUUUULUUUULLLULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6171b884e616313888631388b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULLULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULLULLU row1_ULUUUULUUUULLLULLULLL

end HeunSpectralTrees.Finite.High.Generated
