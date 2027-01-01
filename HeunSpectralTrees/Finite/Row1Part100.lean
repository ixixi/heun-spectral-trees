module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d6308630b18426c686b426b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c604c6063426e0630263031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLLLLLUU row1_ULUUUULUUUULULUULLLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e063026c70270318132c60630263435a13630318131a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLLLLLU row1_ULUUUULUUUULULUULLLLLLL

end HeunSpectralTrees.Finite.High.Generated
