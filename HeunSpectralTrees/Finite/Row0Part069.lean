module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c606c6863434e07036303181a2d686b14263031a116b4358a131818d08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2c60630363431a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULULULUU row0_ULUUUULUUUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c7036303181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634f7a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUUULULULLU row0_ULUUUULUUUUULULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUUULULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUUULULULU row0_ULUUUULUUUUULULULL

end HeunSpectralTrees.Finite.High.Generated
