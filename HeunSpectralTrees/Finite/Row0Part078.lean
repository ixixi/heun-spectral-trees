module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6063434c703703181a2c686b4263031a116b4358a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2c60630363031a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULUUULUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULUUULULU row0_ULUUUULUUUULUUULULL

end HeunSpectralTrees.Finite.High.Generated
