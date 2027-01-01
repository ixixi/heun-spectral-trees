module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c61630a0d6a6b18502c62631163131888630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c6a0c6b63582c717388635b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULLLUUU row0_ULUUULLUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0c6a6b502e717138886b5358c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c620c6263182c636358631b1ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULLLULU row0_ULUUULLUUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULLLUU row0_ULUUULLUUUULLLUL

end HeunSpectralTrees.Finite.High.Generated
