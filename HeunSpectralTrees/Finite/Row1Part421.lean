module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c616c630b4e3719638ca0c62630b18536b531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c56c630b4f71963185a0c6b63185a6315b18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUULLUUU row1_ULUUULLUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6b4c630b63185a0c6b635a6315b18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c6163ca0c63631a631b1ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUULLULU row1_ULUUULLUUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUULLUU row1_ULUUULLUUULLUL

end HeunSpectralTrees.Finite.High.Generated
