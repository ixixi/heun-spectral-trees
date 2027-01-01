module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ec7631b084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ec631a0e382c636b5ac271319630381b158a18c0c2d31c09c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUUUUU row4_UULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac63a0c63717138b898584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e84c7426e27132c6062b18426303158c21363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUULLL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c2c631a7d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULUUULLU row4_UULLUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULUUULU row4_UULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUULUUUU row4_UULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
