module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULLUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e26e730e7363982c627107138163131883189c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULLUUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e32c7363190c736319713189b9cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULLUU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULULLUUU row1_ULUUUULUUUULULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6e2c6363190c63719639b18c84c736318631b18c17343180b89c1ce05a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULLU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULULLUU row1_ULUUUULUUUULULULULLUL

end HeunSpectralTrees.Finite.High.Generated
