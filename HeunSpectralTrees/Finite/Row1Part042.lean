module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c6b0c6363182e2631373898739b1cc14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c626e263130e271373982c62631063138816381318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULUUULLLUUUU row1_ULUUUULUUUULUUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUULU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨164062500,171875000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6f2c6363190c636319739b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,164062500⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e71363990e71363196313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULUUULLLUULU row1_ULUUUULUUUULUUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUUULLLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUUULLLUUU row1_ULUUUULUUUULUUULLLUUL

end HeunSpectralTrees.Finite.High.Generated
