module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ce46222c716070a263318c5b8cc318c2dc6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2e14c701630a0e163188b70b18c45870b18c5b118c602c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce0e371871b022)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLUULULU row3_UULUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLUULUU row3_UULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c63138437188a02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLUULU row3_UULUULLUULL

end HeunSpectralTrees.Finite.High.Generated
