module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULULU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad4c6162a0d7633182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c602c63014d6a6c6063196303180a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614d6a6e06301630b70380b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLUULULLU row3_UUULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUULUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUULULU row3_UUULLUULULL

end HeunSpectralTrees.Finite.High.Generated
