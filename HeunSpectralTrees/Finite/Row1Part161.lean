module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULULUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50d63084d6308630b18426c686b1426b14358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULULUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c686b426e0630263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLULULUU row1_ULUUUULUUUULLLULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e063026c62638132c686342634358a1363031a131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLULULU row1_ULUUUULUUUULLLULULL

end HeunSpectralTrees.Finite.High.Generated
