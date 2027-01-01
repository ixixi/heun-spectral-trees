module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,136718750⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c713639963031a1b898c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULULUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,136718750⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2c6363194c636319630b8985a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULULU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,136718750⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLUUULULUU row1_ULUUUULUUUULULUULLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULULL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,136718750⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f610c617bc84c617bc87bcb18dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUUULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,136718750⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLUUULULU row1_ULUUUULUUUULULUULLUUULULL

end HeunSpectralTrees.Finite.High.Generated
