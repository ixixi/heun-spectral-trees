module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUUUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2c610c63016e2711713888638b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUUUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e2c710c63016e2711713888638b1c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUULUUUU row0_UUULULLUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c6c61630c62630b631318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUULUULUUU row0_UUULULLUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULUU : Verified 0 ⟨⟨1031250000,1050000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac794d630a0c70a638506c61631b18ca630bd8c65070b18c653858c72832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULULU : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6363031194c61631b118ca0e163b18ca70b1818c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULULL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac63194d631ca0d630a6318506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULUL : Verified 0 ⟨⟨1012500000,1031250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULUULULULU row0_UUULULLUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUULULUU row0_UUULULLUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULULL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e26c63026318132c6271363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUULUULULU row0_UUULULLUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULUULUU row0_UUULULLUULUULUL

end HeunSpectralTrees.Finite.High.Generated
