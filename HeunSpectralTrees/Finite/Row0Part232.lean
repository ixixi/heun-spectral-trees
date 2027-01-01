module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ec634c7631a2c63631a631b18d10c63a631d17b18d3d8e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c617bca0e27117138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLUULUUU row0_ULUUULULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨437500000,500000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634f631a2f631a63b18d10c63a63d1631d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨437500000,500000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac614e1630a0e717138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLUULULU row0_ULUUULULLUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨437500000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLUULUU row0_ULUUULULLUULUL

end HeunSpectralTrees.Finite.High.Generated
