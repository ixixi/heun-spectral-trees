module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710c626311631318886e2631173886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c710c626311631318886e7163886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUULUUUUUU row1_ULUUULLUUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22e27110c626311631318886c626311631318886313188b18898e34434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22c6263116e7116313188b0c626311631318886313188b18898c44434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUULUUUULU row1_ULUUULLUUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULUUUUU row1_ULUUULLUUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
