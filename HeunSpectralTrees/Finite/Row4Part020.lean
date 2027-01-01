module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a0c60630a630318502c61630a630b18506315318c0816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c602c463014c6062162310a6c61630a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1a8d602d46b016c462162310b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULULUULU row4_UULUUULUULULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULULUUU row4_UULUUULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac614c6a2c617030a6318510d630a630b81850631318c0816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e02c687014e263106b81630b18c3898c60a0c7026311630380b1c18c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c607014c617030a2d7106381630bc35c60a630380b1c18c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUULULULLU row4_UULUUULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULULULU row4_UULUUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUULULUU row4_UULUUULUULULUL

end HeunSpectralTrees.Finite.High.Generated
