module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ef2e37194e3719631b18ca0c63719631b18ca6381b18cb818d0dc0c606506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUULU : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f794f7971b8ca0f79631b8ca631b18cb1c0d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUULL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨121093750,125000000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0c61630a7bcb8dc6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULUUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUUUULUUUULUULU row1_ULUUUULLUUUUUUULUUUULUULL

end HeunSpectralTrees.Finite.High.Generated
