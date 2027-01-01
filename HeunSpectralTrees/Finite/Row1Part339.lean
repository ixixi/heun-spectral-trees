module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c61713884c617388738b189c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,117187500⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e10e7163886c716388871388b98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUULUULUUUUUUU row1_ULUUUULLUULUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563086c56308630b9c434d686b1436b143158c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULUUUUUU row1_ULUUUULLUULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0d704e1710630b8426d686b18426b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684d686b1426e0634363435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULUUUULU row1_ULUUUULLUULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨109375000,125000000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUULUULUUUUU row1_ULUUUULLUULUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
