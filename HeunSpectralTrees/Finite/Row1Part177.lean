module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c463034c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634c63631a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULUUULULUUU row1_ULUUUULUUULUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c71a2f631a63d10c63631a6318d171b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUULULUU row1_ULUUUULUUULUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63184e063422c6236303181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d784e063022c63623181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULUUULULLUU row1_ULUUUULUUULUUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c622c63631a6318110e063426311631b18d318c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULUUULULLU row1_ULUUUULUUULUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULUUULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULUUULULU row1_ULUUUULUUULUUULULL

end HeunSpectralTrees.Finite.High.Generated
