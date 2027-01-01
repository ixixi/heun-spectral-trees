module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c622c62263110c606b42631b1811630318531818c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c63022c6638d10d686b026b435a11623131858c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLULUULUUU row2_UULUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614c61630a0c57030a630b1818506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a0c60616303180a630b80b118c2506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLULUULULU row2_UULUULLULUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLULUULUU row2_UULUULLULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULLUU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614d630a2d686b4263035a110c62a631163030b5a18c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622c63026318110c62711630b818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLULUULLUU row2_UULUULLULUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e2c5630a0c6a6b1502c62711630b1818c0506b153158c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLULUULLU row2_UULUULLULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLULUULU row2_UULUULLULUULL

end HeunSpectralTrees.Finite.High.Generated
