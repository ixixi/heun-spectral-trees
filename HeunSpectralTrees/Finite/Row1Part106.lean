module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e20e2702c62631063138816c6263116313188863181318831898c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULUL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632e631363990e71363996313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULULULU : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨148437500,156250000⟩,⟨937500000,1000000000⟩,⟨750000000,812500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULULULULUU row1_ULUUUULUUUULULULULULUL

end HeunSpectralTrees.Finite.High.Generated
