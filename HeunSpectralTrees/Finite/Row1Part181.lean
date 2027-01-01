module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨203125000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c6271163181318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c622c63631a6318d10c60634263811631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULULUULLUU row1_ULUUUULUUULULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22c7a63110c702631171b18d318886d6a713886b153189c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULULUULLU row1_ULUUUULUUULULUULLL

end HeunSpectralTrees.Finite.High.Generated
