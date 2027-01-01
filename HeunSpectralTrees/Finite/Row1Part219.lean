module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e063026c62638132c60630263435a1370318131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c70270318136313818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLULULUU row1_ULUUUULUUULLLULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c7022c606342630318116c606342630318116b4358c2135a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e06c63034c62638132e0630270381163431a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLULULLU row1_ULUUUULUUULLLULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLULULU row1_ULUUUULUUULLLULULL

end HeunSpectralTrees.Finite.High.Generated
