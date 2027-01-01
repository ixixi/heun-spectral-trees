module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c6163084e063022c6062b1426318116c702711631388b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUUUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4c62a0c7022e263810638116c63027130b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULUUUUU row2_UULUUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c54c63426c6163030a63813180b0e637138182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULULUUUU row2_UULUUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c2c60610e686301630318084c616308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c2e6063014c60616303180a0c61630863030b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULULUULUUUU row2_UULUUULULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c602e6073014d6063017303980a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ce0c602e271073814e706301631318c389c0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULUULUULUU row2_UULUUULULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULLU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x188d42c46a14c46a16a3580a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e0e702c637063138c14c627107138816b9b18c35cd8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,140625000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULULUULUULLU row2_UULUUULULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULUULU row2_UULUUULULUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULULUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULULUULUUU row2_UULUUULULUULUUL

end HeunSpectralTrees.Finite.High.Generated
