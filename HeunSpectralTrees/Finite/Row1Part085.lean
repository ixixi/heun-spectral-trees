module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULULLUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨128906250,132812500⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2d62b0c61630b630b18584c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULULLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,128906250⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32e37190c636319631b18c84e1630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULULLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨906250000,937500000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUULULUULLULULLUU row1_ULUUUULUUUULULUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULULLL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6b0c6b6b584c6b6b85a0c6b63586b5b5ac2635b58c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨937500000,968750000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULULLU row1_ULUUUULUUUULULUULLULULLL

end HeunSpectralTrees.Finite.High.Generated
