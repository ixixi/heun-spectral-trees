module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18cc0c6263102c626310631318812d6a63106b535a816b535a831818c0896)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622c6263110d6a62b5063535a816e0630270381163031a1381c08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLULULUU row3_UULUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0e63102c6263116b531a884c62631171318839c40a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d2e2710e71631318884c61630a738839c0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLULULLU row3_UULUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLULULU row3_UULUULLULULL

end HeunSpectralTrees.Finite.High.Generated
