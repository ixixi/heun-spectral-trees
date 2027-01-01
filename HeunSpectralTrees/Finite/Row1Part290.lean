module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1c626388b630b18c45a73188b1898c6045b1898c45c48c607bc22d342)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c63116e71063131a832c6301739c0b631318835a9c2c634194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUULUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d706c68738832d6871318836b83898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULULUULUU row1_ULUUUULLUUUUUUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c7116c61703180b4c7137131a196385b181ae0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUUUULULUULU row1_ULUUUULLUUUUUUULULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨117187500,125000000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULULUUU row1_ULUUUULLUUUUUUULULUUL

end HeunSpectralTrees.Finite.High.Generated
