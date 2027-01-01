module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac610c617b884c57308630b8dc426d62862b18426b143158c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d6284c686b1426e063427031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLUUULULU row1_ULUUUULUUUULLUUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604e063026c6263132c686b142634358a137031a13818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c627132e063027031813631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLUUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLUUULLU row1_ULUUUULUUUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
