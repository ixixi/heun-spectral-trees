module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc7020e257031813884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e20e06284e263106)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0c2d7107014c70271163131883180a0e2563830a63130b898c418c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUUULLUUU row3_UULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac6e57130e562b63130b898584e86b1c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUUULLUU row3_UULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ec63184e22c763b0a62b81853158a9863883c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUUULLU row3_UULUUUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUUUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUUULU row3_UULUUUULL

end HeunSpectralTrees.Finite.High.Generated
