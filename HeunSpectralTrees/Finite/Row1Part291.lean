module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c71363189a6313118c09b1889c2c614d342)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626e263132e270b631318990e063436313189963131c45b5c1c4c620c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c632c63638990c636319631b18c0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUUUULULULLU row1_ULUUUULLUUUUUUULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨117187500,125000000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULULULU row1_ULUUUULLUUUUUUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨109375000,117187500⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1f71a631b1c4d371b8d39c2d8c4c7169a428)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
