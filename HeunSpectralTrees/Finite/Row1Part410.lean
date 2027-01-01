module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x188e1606c470b034c717073188b1c4370b4398c45e21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2e710c626311631318886e263117318886313188b1898c44434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e10e63116318886e163063188b1c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLUUUULULUULU row1_ULUUULLUUUULULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULULUUU row1_ULUUULLUUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c606c6234d60630b18436303185c21a2e37a63581b188d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLUUUULULUU row1_ULUUULLUUUULULUL

end HeunSpectralTrees.Finite.High.Generated
