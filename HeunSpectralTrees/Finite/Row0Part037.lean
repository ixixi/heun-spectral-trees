module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c6c62630b2c71638863180b71388b89c4431c58e2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLUL : Verified 0 ⟨⟨975000000,993750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c6c6263032c71638870b84371388b89c4431c58e2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨31250000,62500000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUULLUU row0_UUULULLUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLUUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63630318194c79631b1818c0ca0e163b18ca70b1d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLUUL : Verified 0 ⟨⟨993750000,1012500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac63194d6318ca0c630a6b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLUU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULUULLLUUU row0_UUULULLUULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLULU : Verified 0 ⟨⟨975000000,993750000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c636303194c61631b1818c0ca0e1630318ca70b1d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLULL : Verified 0 ⟨⟨975000000,993750000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6394d6318ca0e7117138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLUL : Verified 0 ⟨⟨975000000,993750000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 1 row0_UUULULLUULUULLLULU row0_UUULULLUULUULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLU : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUULLLUU row0_UUULULLUULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩,⟨0,31250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c606c63026318132c6271363181318c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULLL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,31250000⟩⟩ := by
  exact Verified.join 2 row0_UUULULLUULUULLLU row0_UUULULLUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUULL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULUULLU row0_UUULULLUULUULLL

end HeunSpectralTrees.Finite.High.Generated
