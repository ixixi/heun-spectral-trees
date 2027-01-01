module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULUUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac0d606d606b434c6063016b03185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULUUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c4616c61686303180b4f71738871bcbde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUUULUUU row1_ULUUUULUUULLUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2c610d606b434c636318635b1ac22d630b70b581a630b43118c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUUULUU row1_ULUUUULUUULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc0c602f7073014c6063017303180a2c5630b630b185a630b18188510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULLL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d0c6163084d68631b1422d6863185a6b435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUUULLU row1_ULUUUULUUULLUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLUUUUULU row1_ULUUUULUUULLUUUUULL

end HeunSpectralTrees.Finite.High.Generated
