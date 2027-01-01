module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e20e02c62631810638814e07030a2c7061631318e83180a631516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d7284e86b1426e27132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUUULU row1_ULUUUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef0c702c6363187bc14f78631b1c2631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac56c630c61630b62b1584c636318631b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6063034c562b630b185a0c63631a631b1588d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUUUUULU row1_ULUUUULULUULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUUUUUU row1_ULUUUULULUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c2c787014c60617bc318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,171875000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630c782c6363187b18c14c63787bc1631b18c3de0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULUUUULU row1_ULUUUULULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULUUUUU row1_ULUUUULULUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
