module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f71a6313189a631b18d3188988e14d342)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c626e263132f71a631318990c626313631318996313189b189c0e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c732c6271318990e7137318997389b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUUUULLUULLU row1_ULUUUULLUUUUUUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨117187500,125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULLUULU row1_ULUUUULLUUUUUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,117187500⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x1e2631a63d398c4d3639b98c4d31898e2d8e2c71169a428)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
