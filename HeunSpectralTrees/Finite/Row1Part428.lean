module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04e22e0631a63110c686b42631811631b18d31818c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c617084d6862b18422e371a6b4315a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0d684c6063422c6263035a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULUULULULU row1_ULUUULLULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUULULUU row1_ULUUULLULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c63026311630318d31c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULLL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e63110c6271063031811713118c0884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULUULULLU row1_ULUUULLULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULUULULU row1_ULUUULLULUULULL

end HeunSpectralTrees.Finite.High.Generated
