module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4d2c62710e71063016d71063032c627163138871318839c0b62b984318590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e84c616c72e617130863030b6313190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUULUUU row4_UULUUULUULUUL

end HeunSpectralTrees.Finite.High.Generated
