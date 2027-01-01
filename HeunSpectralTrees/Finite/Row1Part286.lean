module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULLUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c617bca0f7971b8ca71b8cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULLUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad4c61630a0c61630a638bde506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLUUUUUUULUUUULLUUU row1_ULUUUULLUUUUUUULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c6a6b18506c6a6b18506b18531858c2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUUUULUUUULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUUUULUUUULLUU row1_ULUUUULLUUUUUUULUUUULLUL

end HeunSpectralTrees.Finite.High.Generated
