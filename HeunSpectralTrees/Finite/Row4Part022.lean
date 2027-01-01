module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0d684c6063022d606b02630318110d686b4263031811630b18531858c2886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUULU : Verified 4 ⟨⟨1045898437,1062500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c2c4c6170a6d60630a630b18532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUULL : Verified 4 ⟨⟨1029296875,1045898437⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2d0d604c6168630b426d6862b4263030b185c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row4_UULUUULUULLLUULU row4_UULUUULUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULLLUUU row4_UULUUULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c60614c6063026318110c763026311631b18531c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLULLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c616c6163084c636b422c61630a70381b18510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLULLL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c606c5684c636b422d686b026381b5a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULUULLLULLU row4_UULUUULUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULUULLLULU row4_UULUUULUULLLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULUULLLU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULUULLLUU row4_UULUUULUULLLUL

end HeunSpectralTrees.Finite.High.Generated
