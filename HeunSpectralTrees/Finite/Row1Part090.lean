module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLLU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0c61630a630bde506d6318630b18c2630b1843185ef2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLLL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6a0d6a6b18506c6063426b4358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULLLLU row1_ULUUUULUUUULULUULLULLLLL

end HeunSpectralTrees.Finite.High.Generated
