module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c614c61630a6c61630a630b8d8534c6163030b6303180b9818c05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50d63086c56308630b9c434c6863436b14358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULUULLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,140625000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULUULLLULU row1_ULUUUULULUULUULLLULL

end HeunSpectralTrees.Finite.High.Generated
