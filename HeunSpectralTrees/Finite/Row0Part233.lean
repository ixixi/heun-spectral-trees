module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c634f631a2c63631a631b18d10f631a6318d1631b18d31d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c622c6163ca0e2711631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLUULLUU row0_ULUUULULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c634f631a2f631a7b18d10c63a631d16318d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e22e27110e27117138886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULLUULLLU row0_ULUUULULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULLUULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULLUULLU row0_ULUUULULLUULLL

end HeunSpectralTrees.Finite.High.Generated
