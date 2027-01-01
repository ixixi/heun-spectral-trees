module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61630a0c63631a6318d02c61630a630b185063b185318c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLUUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c684f63022c686b426318116c61631b0a630b181853631b18d318d8c6990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUULLUUU row1_ULUUUULUUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54c62a6c6263530c626310631318832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c622c70263116c630a631853631318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULUULLULU row1_ULUUUULUUUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨171875000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULUULLUU row1_ULUUUULUUUULUULLUL

end HeunSpectralTrees.Finite.High.Generated
