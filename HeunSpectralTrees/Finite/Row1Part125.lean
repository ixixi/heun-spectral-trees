module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c630e3702c736318631b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,148437500⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c6a0c6263102e2707301631388389c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULLULLUUUU row1_ULUUUULUUUULULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c6263110c636319739b18c84c6171b8871b8b18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLULLUUU row1_ULUUUULUUUULULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c637182c6063017303180b4e3707381631b8c38de0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e371631b18c84c617308730b8dc422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLULLULU row1_ULUUUULUUUULULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLULLUU row1_ULUUUULUUUULULLULLUL

end HeunSpectralTrees.Finite.High.Generated
