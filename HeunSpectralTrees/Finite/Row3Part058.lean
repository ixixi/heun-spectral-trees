module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c62d0c627b1163886c62631170bd0630310b8d88531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c60621630310a630b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2e14c620c6301638ca70b8506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLUUUULULU row3_UULUULLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLUUUULUU row3_UULUULLUUUULUL

end HeunSpectralTrees.Finite.High.Generated
