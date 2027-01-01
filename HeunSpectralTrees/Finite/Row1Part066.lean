module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUUU : Verified 1 ⟨⟨1157552083,1166666667⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1a8d42e24713016c62463130178a3189a0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUULUU : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨968750000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c63635a0c61630b630b185a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUULUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨937500000,968750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c61630b4c61631a0d6b62b185a6b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUULU : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULUUUULUU row1_ULUUUULUUUULULUULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUULL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6b4c6a0c63631a63502f7971b8ca6b1850631b5ad35a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUUL : Verified 1 ⟨⟨1148437500,1157552083⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULUUUULU row1_ULUUUULUUUULULUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULUUUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULUUUUU row1_ULUUUULUUUULULUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
