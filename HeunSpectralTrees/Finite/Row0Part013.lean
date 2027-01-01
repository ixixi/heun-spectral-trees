module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0e1684c63026c630a6318507138832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c614c70a0e27106d630a63185063538832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUULUUUUU row0_UUULUULULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c622c6063016e26311630388b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULUUUU row0_UUULUULULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e34c71a0f71a7b8d02c60631b18c263b58d3d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUULUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec6b4f71a0e363185a71b1c2d02c76b1a6b18d0631b185c2d318dc2d6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULLUULUULUU row0_UUULUULULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c44c63022c6226318116c62631811631318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULULLUULUULU row0_UUULUULULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULLUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULUULULLUULUUU row0_UUULUULULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
