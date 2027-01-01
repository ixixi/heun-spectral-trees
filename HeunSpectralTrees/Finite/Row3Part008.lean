module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4d630a0d63107032)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614c626c716b70380b185a0c61631ca63b18cb18d8c65063531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUULLLU row3_UUULLUULLLL

end HeunSpectralTrees.Finite.High.Generated
