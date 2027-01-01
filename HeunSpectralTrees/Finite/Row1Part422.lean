module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e34c60c61630a630b18502f3606313188b198e2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6170a0c61630a630b18502c66311631888630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUULLLU row1_ULUUULLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e606226385b1cc31c2dd61362311311c2d0d88e16869a28)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
