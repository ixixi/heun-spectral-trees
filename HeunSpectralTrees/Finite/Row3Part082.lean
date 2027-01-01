module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2c63586318c14d63de4278c6116c6318da42631ea1371d38996)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,125000000⟩,⟨375000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e32e071b85ceb2190e370b85c6587bcbc21ad690df4c62a6432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,125000000⟩,⟨250000000,375000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1f590eb6bde432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULLLU row3_UULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULLU row3_UULLUULLL

end HeunSpectralTrees.Finite.High.Generated
