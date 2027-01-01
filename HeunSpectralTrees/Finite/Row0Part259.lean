module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e32c6263190c636319703189b1c4c84f61631bc8631b18cb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c61713c84c78630b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULULLU row0_ULUUULLUUULULLL

end HeunSpectralTrees.Finite.High.Generated
