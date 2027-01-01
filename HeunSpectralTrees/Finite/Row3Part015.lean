module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac54c62710c6302631163138884e2710730b98422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614c5630a0c6063022c606302631163d318886b1535a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUUUUUU row3_UULUUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c562a0e27163138884c707318822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad4c562a0e7102c627163813188863131a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUUUULU row3_UULUUULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUUUUU row3_UULUUULUUUUUL

end HeunSpectralTrees.Finite.High.Generated
