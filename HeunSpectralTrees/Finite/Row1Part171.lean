module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULLUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084d6308630b98426c686b436b14358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULLUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c686c686b434e070363031a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLLULLUU row1_ULUUUULUUUULLLLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06e063034c63631a2c60634363435a1a70381b1818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLLULLU row1_ULUUUULUUUULLLLULLL

end HeunSpectralTrees.Finite.High.Generated
