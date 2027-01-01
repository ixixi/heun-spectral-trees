module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x188c42c46216c46216a310b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e0c62702c6a706313816d631a7106bd388162b18d3188358c69c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUUUULLUU row1_ULUUUULUUUULULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLLU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c616c462162310b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLLL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c0e2682c62686313416c62706313816353831a9c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULLL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUUUULLLU row1_ULUUUULUUUULULUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUUUULLU row1_ULUUUULUUUULULUUUULLL

end HeunSpectralTrees.Finite.High.Generated
