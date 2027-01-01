module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606c6063034c6370381a2c6063426303181163435a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2e063036303181a631b1c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULUUULULUU row0_ULUUUULUUULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634f7a2c63631a631b18d10c63631a631b18d1631b1c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULUUULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUULUUULULU row0_ULUUUULUUULUUULULL

end HeunSpectralTrees.Finite.High.Generated
