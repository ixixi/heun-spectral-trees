module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6a0e716b506c6b635a7bcb1ad02c6271303630b18439c5ce2190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0e3631a630b18502e3631a630b1853858c2810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULUULUULUU row1_ULUUULLULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c6a0c6a63502c606b43635b1c2c14c62635318817303181ad0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULUULUULU row1_ULUUULLULUULUULL

end HeunSpectralTrees.Finite.High.Generated
