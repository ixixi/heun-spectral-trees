module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLLUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c71070ba194d6b5074318c21978b1c43898c418d4d6a0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac7194e063819630381ac620ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLLLLUU row3_UULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c7022c638318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLLLLU row3_UULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULULUU : Verified 3 ⟨⟨818181818,954545454⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cac6c56ba831ca71d530f1072)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
