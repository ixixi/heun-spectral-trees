module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2e636390c763963131b1c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6e2632c626313631318990c687136343196b831a1b9c18c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULULULUU row3_UULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c54c622c626311631514c61630a7031813188a62b18531858c2910)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULLLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c637031a2e063027038116b1c358e114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac684e2732c6a6b5063431a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULULULLLU row3_UULUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULULULLU row3_UULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULULULU row3_UULUULULULL

end HeunSpectralTrees.Finite.High.Generated
