module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4e26c627132c627136381318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c6163c84c606b426c636318630b5b1d8e42634385c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2e10c6163084c6063026c63631870b1b1858c263035c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLULUUULU row1_UULUULLULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLULUUUU row1_UULUULLULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c634c763a2c7631a63b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUULLU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0e06e1630863034d686303630b1843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6d6863034c68703630b1843181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULLULUULLU row1_UULUULLULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULLULUULU row1_UULUULLULUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLULUUU row1_UULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c6063014e163180a6c6163031a0a630b18c0530c63a71319631d3898c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ad6c6363194f79631b818ca0c6263811631318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULLULULU row1_UULUULLULULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULLULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULUULLULUU row1_UULUULLULUL

end HeunSpectralTrees.Finite.High.Generated
