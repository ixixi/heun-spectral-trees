module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0d62a630b18502c6178630b8c2630b1853185ec2810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d6a0c626b502d606b026b5358c2810)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUULLUUUUU row0_ULUUULLUUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d6284c686b422e17070bc26b18431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604c6063022c46b0263435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUULLUUULU row0_ULUUULLUUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULLUUUU row0_ULUUULLUUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c622e62358116e635340c62311173d81c6c08b71cca04)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULLUUU row0_ULUUULLUUULLUUL

end HeunSpectralTrees.Finite.High.Generated
