module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c60630270318116e06302703181163435a131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c62638132c62631163031a131818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLULLUUU row1_ULUUUULUUULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c606302630318116c62703811630318131a1ad08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e0702638116c626311630318131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLULLULU row1_ULUUUULUUULLLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUULLLULLUU row1_ULUUUULUUULLLULLUL

end HeunSpectralTrees.Finite.High.Generated
