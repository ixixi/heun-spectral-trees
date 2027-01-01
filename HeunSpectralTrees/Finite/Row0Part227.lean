module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b630b185a0c61630a630b1853630b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b4d630b630b185a0c6b630b185a6b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULLLLU row0_ULUUULULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
