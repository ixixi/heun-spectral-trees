module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614c6a2c686b42630318110c5630a63516b435a131818c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2e07014c61630a2c6173086b0b9c4262b1431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a2c56308630b18426b43158a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUULLLLULU row4_UULUUULUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULLLLUU row4_UULUUULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e2c563030a0e27162b1818506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac614c62a2c70363116b1435a0a0c5630a63151703181b158c21318dad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULLLLLU row4_UULUUULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUULLLLU row4_UULUUULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
