module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLUUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c604c7022d6863016b43180a0c61630a630b1818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c604c7022c61630a2c6173086b0b584263030b1818510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUUUULLUUU row4_UULUUULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c60616303180a0c562a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e0614c5630a2c60616303180a630b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUUUULLULU row4_UULUUULUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUUULLUU row4_UULUUULUUUULLUL

end HeunSpectralTrees.Finite.High.Generated
