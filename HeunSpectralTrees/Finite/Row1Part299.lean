module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULUUU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c686b432d7071318836b83898c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c626c6263132c686b83631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULUU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUUUUULUUU row1_ULUUUULLUUUUULUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c630371318990c7136318197031a1b1818d0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUULU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUUULUU row1_ULUUUULLUUUUULUUUUULUL

end HeunSpectralTrees.Finite.High.Generated
