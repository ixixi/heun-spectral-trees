module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6263110c62631170381318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18cc622c6263116c63116313181888b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLUUUULLUU row3_UULUULLUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e07016380a0c61630a630b818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c61630a0c5630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLUUUULLLU row3_UULUULLUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLUUUULLU row3_UULUULLUUUULLL

end HeunSpectralTrees.Finite.High.Generated
