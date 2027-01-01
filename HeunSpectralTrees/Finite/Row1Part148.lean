module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c632f71a63190e7363196313189b9c4c84e61631bc8631bcb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6f2c7363190c6363197389b1cc84e61631b8871b8b18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUUUULUU row1_ULUUUULUUUULLLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULLU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c6163084d6308630b98426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,148437500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610e61631bc84c6171b88730b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULLLUUUULLU row1_ULUUUULUUUULLLUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUUUULU row1_ULUUUULUUUULLLUUUULL

end HeunSpectralTrees.Finite.High.Generated
