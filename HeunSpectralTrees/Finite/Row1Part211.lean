module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c7022c606342638116c686b4263031a116b4358c6131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116e063026381163031a138d8c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLUUUUUU row1_ULUUUULUUULLLUUUUUL

end HeunSpectralTrees.Finite.High.Generated
