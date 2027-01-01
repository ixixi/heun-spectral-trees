module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c0c61630a63180b18502e4630b1853c2dc2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614d46a20c61630a630b18502e6311623110630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUULULLU row0_ULUUULLUULULLL

end HeunSpectralTrees.Finite.High.Generated
