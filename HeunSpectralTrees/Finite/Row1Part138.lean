module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084d62862b18426c686bc263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c6063426c702638132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUUUUUUU row1_ULUUUULUUUULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7026c6263132c60634263031a13638131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLUUUUUU row1_ULUUUULUUUULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce6c632c6271373990c626313739963813189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUUUUU row1_ULUUUULUUUULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
