module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0c626b502d6a630b18d06b8538d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c620e063022c626b5063435a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLULLUUU row1_ULUUUULUUUULULULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c622e631070318116d71073188163131a831898d40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULLLULLUU row1_ULUUUULUUUULULULLLULLUL

end HeunSpectralTrees.Finite.High.Generated
