module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e7110c626311631318886e27171388631388b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e710c626311631318886e616b50738b89c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUUUUUULUU row1_ULUUULLUUUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨937500000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c62631163d318886e7173887138b189c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULLL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨875000000,937500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e2710c627163138886c62635063535a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLUUUUUUUULLU row1_ULUUULLUUUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUUUUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUUUUUULU row1_ULUUULLUUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
