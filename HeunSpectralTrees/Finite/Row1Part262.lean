module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c2f7863014c60617bc3180a0e0630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae0614c61630a0c626318102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULLUUUU row1_ULUUUULULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac50e617b084c6063017bc3180a0c60630a630b1818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c614c6163030a0c62631502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULLUULU row1_ULUUUULULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUULLUUU row1_ULUUUULULUULLUUL

end HeunSpectralTrees.Finite.High.Generated
