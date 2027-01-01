module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLUUU : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d6c632c6263816b18135c40b0c63631962b18531a9c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLUUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6e1630b2c6171380b635358c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLUU : Verified 5 ⟨⟨902343750,966796875⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row5_UULUULLLUUU row5_UULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLUL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2f090e163180863a0b1858c0e04432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLU : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULUULLLUU row5_UULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLLL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac792c631170b58d2990c7975b1ac86b58d683158c2c560b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUULLL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row5_UULUULLLU row5_UULUULLLL

set_option maxHeartbeats 20000000 in
theorem row5_UULULUU : Verified 5 ⟨⟨773437500,902343750⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ae2a616ab0e072)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULULUL : Verified 5 ⟨⟨773437500,902343750⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e063a810c61638f213d8c6b0882c6379718431858c6c72131c509c54c82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULULU : Verified 5 ⟨⟨773437500,902343750⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULULUU row5_UULULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULULLUU : Verified 5 ⟨⟨837890625,902343750⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c72c68630b743594d7431ca71516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULULLUL : Verified 5 ⟨⟨837890625,902343750⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e02c61630b2e1631e4170b5c64318c218c610594)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULULLU : Verified 5 ⟨⟨837890625,902343750⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row5_UULULLUU row5_UULULLUL

set_option maxHeartbeats 20000000 in
theorem row5_UULULLL : Verified 5 ⟨⟨773437500,837890625⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e1630b2c6387d162b0b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULULL : Verified 5 ⟨⟨773437500,902343750⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row5_UULULLU row5_UULULLL

set_option maxHeartbeats 20000000 in
theorem row5_UULUL : Verified 5 ⟨⟨773437500,902343750⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULULU row5_UULULL

end HeunSpectralTrees.Finite.High.Generated
