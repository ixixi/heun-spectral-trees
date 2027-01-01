module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3790f79631b18c84f79631b18c8631b8cb1cd8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLULUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ee2f794e3719631b18ca0e3719631b18ca631b18cb1c0d8e26506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLULU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLULLULUU row1_ULUUUULUUUULULUULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLULL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0c61630a7b0bde506d6308630b1842630b1843185ef2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULLULU row1_ULUUUULUUUULULUULLULLULL

end HeunSpectralTrees.Finite.High.Generated
