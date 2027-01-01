module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac630e363184c686bc22d62862b184263435e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684e063022c6063427038116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUULUUUU row1_ULUUUULUUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c622c70263116c606342703181163431a13818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLUULUUU row1_ULUUUULUUUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
