module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLUUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨562500000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d7184c686bc22c623623181a631b188d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨500000000,562500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c6063022c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUULLUUU row1_ULUUUULUUULLUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7022e3631a7b8d10c6063427031811631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUUULLUU row1_ULUUUULUUULLUUULLUL

end HeunSpectralTrees.Finite.High.Generated
