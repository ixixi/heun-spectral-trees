module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLLU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac630c6163184d686b18422c616358630b5ac26b1843158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLLL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684e063022c686b14263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLUULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLUULLLU row1_ULUUUULUUUULULUULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUUUUU : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c0c62686e606313032c62686b1538836313431a9c194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUUUUL : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c42d46a16e606a16313038980b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULUUUUU : Verified 1 ⟨⟨1143880208,1148437500⟩,⟨128906250,132812500⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULUUUUUU row1_ULUUUULUUUULULUULLULUUUUUL

end HeunSpectralTrees.Finite.High.Generated
