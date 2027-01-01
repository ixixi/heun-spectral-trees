module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0d62a62b1502c61630a630b185062b1853158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0e263502c5630a630b18506353158a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLUUUUUUU row3_UULUULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0d62a6b8d02c61630a630b15062b15315a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c5630a0e263102c5630a630b1850631358a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLUUUUULU row3_UULUULLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLUUUUUU row3_UULUULLUUUUUL

end HeunSpectralTrees.Finite.High.Generated
