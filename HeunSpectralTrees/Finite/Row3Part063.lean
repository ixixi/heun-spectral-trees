module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c602e363014c6217ca0c6163030a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614e170a0c61630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLULUULUUU row3_UULUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c4610c60701731084c56308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c61630a0c56308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLULUULULU row3_UULUULLULUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLULUULUU row3_UULUULLULUULUL

end HeunSpectralTrees.Finite.High.Generated
