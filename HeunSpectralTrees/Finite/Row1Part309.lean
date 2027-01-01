module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef2f7194e3719631b18ca0c636319631b18ca631b18cb1c0d8e06506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLUUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163c84c717b8c87bcb8d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUULLUUU row1_ULUUUULLUUUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLULU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e790c717b8c84f719631b18c871b18cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLULL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c6163084c616388630b9e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUULLULU row1_ULUUUULLUUUUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUULUULLUU row1_ULUUUULLUUUUULUULLUL

end HeunSpectralTrees.Finite.High.Generated
