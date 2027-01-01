module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0c602c637873814c60621630b185a0c4616303180a630b118502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULUUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc0c602e37073814c60621630b185a0c4616303180a630b118502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULUULULUUU row1_ULUUUULUUUULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c60614c61630a0c5630a62b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c60614c61630a0c61630a62b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULUULULULU row1_ULUUUULUUUULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,171875000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULUULULUU row1_ULUUUULUUUULUULULUL

end HeunSpectralTrees.Finite.High.Generated
