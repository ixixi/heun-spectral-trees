module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6a6b502e170a70b850630b18d31ad8d6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce0c6063022c6a6b5070b1843858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUULLUUUUUU row1_ULUUUULLUUUULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c6863422d7086b842630b18431858d6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6063426c6063026b84385c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUULLUUUULU row1_ULUUUULLUUUULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUULLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUULLUUUUU row1_ULUUUULLUUUULLUUUUL

end HeunSpectralTrees.Finite.High.Generated
