module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUULUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e06c632e0634370318194c6063437031a196b8398c41b1a1ae20ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUULUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c6363194c70363197031a1b818c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUULU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULLUULUU row1_ULUUUULUUUULULUULLULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUULL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2f614f7971b8ca0f7971b8ca631b8cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,128906250⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULLUULU row1_ULUUUULUUUULULUULLULLUULL

end HeunSpectralTrees.Finite.High.Generated
