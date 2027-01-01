module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c604c6226c6a63507138832c630263136231813188990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c6e2632e263713190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULULUU row0_UUULUULULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULLUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0d684c606b426c6071b8c26303185c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULLUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e34c71a0c60630b8426c71a638d063185318c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUULULLUU row0_UUULUULULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULLL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c4c622e263116e26311713188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULULLU row0_UUULUULULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLUULULU row0_UUULUULULLUULULL

end HeunSpectralTrees.Finite.High.Generated
