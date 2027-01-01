module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨906250000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c7026c62638132e0630263431a1370318131818d0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUULUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,906250000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626c6263132c702703181363813818c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUUUUUULUU row1_ULUUUULLUUUUULUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUULL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626e63132c626313631318990e263136313189963131c09b1898e04c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUUUULU row1_ULUUUULLUUUUULUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
