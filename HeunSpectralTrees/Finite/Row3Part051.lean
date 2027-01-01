module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4e3110c719631c40a63188b98e26431c65cc63132102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac54e26e06162b63030b15a0e5713087030b6388318c0139c0b1c098c4584)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
