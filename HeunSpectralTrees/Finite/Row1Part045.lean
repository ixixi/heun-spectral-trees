module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c630a631502c61630a62b18506315318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c684c6063426c702638132c6163030a630b11853631b185318c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUULUUUU row1_ULUUUULUUUULUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c562b4c63631a0c4636303181a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e0634c627132c63630b15a631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUULUULU row1_ULUUUULUUUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULUULUUU row1_ULUUUULUUUULUULUUL

end HeunSpectralTrees.Finite.High.Generated
