module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc62702e471b8d318816c6263138171231898c4dcf40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨687500000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e263990e371a7038d16238d31898c4c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,687500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e170a0c626311631381c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULUULLLLU row1_ULUUUULLUULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULUULLLU row1_ULUUUULLUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c8c637182e34623181b1ac14f38d146303181bc6435a1ae0dc632116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f602c4631b814c4631b817a318d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUULULUUULU row1_ULUUUULLUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨109375000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUULULUUUU row1_ULUUUULLUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,109375000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLUULULUUU row1_ULUUUULLUULULUUL

end HeunSpectralTrees.Finite.High.Generated
