module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c630f782c6363158631b18c14c63787bc1631b18c318d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c68c63702c6b471389bc14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606c632e2631362b1590c686b43703181963535a9b1858c2c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,140625000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULLULUULU row1_ULUUUULULUULLULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULLULUUU row1_ULUUUULULUULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨140625000,156250000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c2f7863014c60617b43180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,140625000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e30f782c6363196b5b18c84e36a17238d80a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULUULLULULU row1_ULUUUULULUULLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULLULUU row1_ULUUUULULUULLULUL

end HeunSpectralTrees.Finite.High.Generated
