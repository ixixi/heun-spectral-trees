module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c60634c630263132c636231a63181318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c63026c46b0262358132c630263181363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLULLUUUU row0_UUULUULULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c606c607132c607137138990c62623196313818c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLULLUUU row0_UUULUULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6d684c636231a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c6063034c63026318132c6263181363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLULLULUU row0_UUULUULULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f4c631a2c7a6318d10c626311631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLULLULU row0_UUULUULULLULLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULLULLUU row0_UUULUULULLULLUL

end HeunSpectralTrees.Finite.High.Generated
