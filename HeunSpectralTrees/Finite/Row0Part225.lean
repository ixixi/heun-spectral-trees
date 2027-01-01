module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a0c63631a631b18d02c61630a630b1850631b18d318d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e34c61631a0c71a7b18d02c630a630b18506318d358c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULLULU row0_ULUUULULUULLULL

end HeunSpectralTrees.Finite.High.Generated
