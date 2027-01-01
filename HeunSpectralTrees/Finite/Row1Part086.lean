module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c703638994e2630371381963435c1b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c6363194c6363196381b1c4ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULLUUUUU row1_ULUUUULUUUULULUULLULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614f797bca0f617bca71b8cb18d8c6506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLUUU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULLUUUU row1_ULUUUULUUUULULUULLULLUUUL

end HeunSpectralTrees.Finite.High.Generated
