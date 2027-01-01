module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c606e617138863434c616308703630b1843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLUUL : Verified 1 ⟨⟨875000000,947916666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c606c6163630b184c61630863630b18431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLUU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLUUU row1_UULUULLUUL

end HeunSpectralTrees.Finite.High.Generated
