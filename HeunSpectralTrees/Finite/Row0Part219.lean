module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c63631a631b18d10c63631a631b18d1631b18d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f794f79631b18ca0c7a63116318d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUULLLU row0_ULUUULULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
