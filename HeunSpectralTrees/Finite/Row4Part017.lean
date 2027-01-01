module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0d604d686b422c6271b510c61686b426b431ad16b1385a886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad0d684d606b022d6071a630318110c56862b426b435a11630b8531858c2886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUULLUUU row4_UULUUULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2d4c61630a6d606a26b4358132e6313631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac0d44e1686b026e1686b02630b43185a132c626b136b1385a990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUULLULU row4_UULUUULUUULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUULLUU row4_UULUUULUUULLUL

end HeunSpectralTrees.Finite.High.Generated
