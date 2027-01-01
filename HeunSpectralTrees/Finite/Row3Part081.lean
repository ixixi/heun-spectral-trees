module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d4e170a0c7106b8a832e317070b02630385c21358c218e2f10990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e0c7432c6301631318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULULLUUU row3_UULLUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c626310631202)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULULLUU row3_UULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,125000000⟩,⟨250000000,375000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18f0271202c6163031c6507138cb1c65ae20c7032832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULULLU row3_UULLUULULLL

end HeunSpectralTrees.Finite.High.Generated
