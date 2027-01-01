module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c54e57431bca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac6162b4e31a2c628714362b19730b189c4439858c4e221b58d418e50ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULLUU row3_UULUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac7614c76163130b8985a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ec2e8743713594c6308631843743159631358a83985ac6141b98d41cc6a0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULLLU row3_UULUUULULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULULLU row3_UULUUULULLL

end HeunSpectralTrees.Finite.High.Generated
