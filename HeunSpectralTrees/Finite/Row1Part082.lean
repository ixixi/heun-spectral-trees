module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULUUU : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x188c46c46232d473036235194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULUUL : Verified 1 ⟨⟨1139322916,1143880208⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26c7132e7136b8990c60634363131a1963131a9b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨968750000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULUULUUU row1_ULUUUULUUUULULUULLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c632c6363190c71363196b89b5cc84c6363196311b188ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULUULUU row1_ULUUUULUUUULULUULLULUULUL

end HeunSpectralTrees.Finite.High.Generated
