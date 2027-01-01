module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc2e610e27063014c60617303180a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614d620c6263102c462a6310631318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c622c6263110c626310713816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUUUUUULU row4_UULUUULUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUUUUU row4_UULUUULUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUULU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨218750000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1aae610e261713084c60616b83180a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUULLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c620e7102d62a62b1850631318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4e22c630a63110c5630a6311630b185318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUULL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUUUUULLU row4_UULUUULUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUUUUULU row4_UULUUULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUUUUUU row4_UULUUULUUUUUL

end HeunSpectralTrees.Finite.High.Generated
