module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec72c6363194e0637031963031b818ca0c6271163b0b1d8506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLULU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e0614c607016383180a0c6302634358a102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63084c636b1c22c616b08630b9c42630381b18d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULULLULU row3_UULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULULLUU row3_UULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c76390f79631b18c84c6286b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae26390d696b184358c84e863184270318c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULULLLU row3_UULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULULLU row3_UULUULULLL

end HeunSpectralTrees.Finite.High.Generated
