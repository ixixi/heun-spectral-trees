module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c606234c6b426318132c6363031a631813188990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUULU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188e1684c6b026c6071b842630385c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUULL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6163084c6070b426c60631b18c263031858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLULLLUULU row0_UUULUULULLULLLUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLULLLUUU row0_UUULUULULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c634e27132c6063037138990c63026303196318131818c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLULLLUU row0_UUULUULULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c6063034c63026318132c607bc2631b1d8e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c6063034c4636b43581a2c6063b1c2631b1d8e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLULLLLUU row0_UUULUULULLULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c634c631a2c631a6318d10e2631171318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLULLLLU row0_UUULUULULLULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLULLLU row0_UUULUULULLULLLL

end HeunSpectralTrees.Finite.High.Generated
