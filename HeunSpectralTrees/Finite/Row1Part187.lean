module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c637190c736319635b18c84d630b71bc8630b185b158c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee2c637190e3719631b18c84e616b587b8b158c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUULLUUU row1_ULUUUULUUULLUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2e710e371971bc84c606b436b4315a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e6171bc84c636318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLUUUULLULU row1_ULUUUULUUULLUUUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLUUUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLUUUULLUU row1_ULUUUULUUULLUUUULLUL

end HeunSpectralTrees.Finite.High.Generated
