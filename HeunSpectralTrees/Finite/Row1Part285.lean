module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨117187500,121093750⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ee348c636381a7dc6882fb8d14703181b181ad0d3ee348416)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨117187500,121093750⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c48f7071b8c22e71a4631b8c318d8d6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUUUULUUUULULUU row1_ULUUUULLUUUUUUULUUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULLU : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨117187500,121093750⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f794f7971b8ca0e3719631b18ca631b18cb1c0d8e06506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULLL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨117187500,121093750⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0c617bca7bcb8dc6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULULL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUUUULUUUULULLU row1_ULUUUULLUUUUUUULUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULUUUULULU row1_ULUUUULLUUUUUUULUUUULULL

end HeunSpectralTrees.Finite.High.Generated
