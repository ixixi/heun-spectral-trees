module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨562500000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae30c6163184d71862b18c22c63718635b18c2623181b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨500000000,562500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c6063422d686b42631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUULLLUU row1_ULUUUULUUULLUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604e063022c606302631b18d10c686b4263431a116b438da1318d8c46886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUUULLLU row1_ULUUUULUUULLUUULLLL

end HeunSpectralTrees.Finite.High.Generated
