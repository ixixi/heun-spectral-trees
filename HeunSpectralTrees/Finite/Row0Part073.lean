module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c686b434e07036303181a2d686b1426b4358a136303181b1a18d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6063034c63631a2c60630363431a1a631b181c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUUUULU row0_ULUUUULUUUULUUUUULL

end HeunSpectralTrees.Finite.High.Generated
