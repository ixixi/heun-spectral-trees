module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨843750000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6b0c6b6b584c6b6b185a0c6b6358635b5ac2635b58c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨812500000,843750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e10c637184c63631a0c5718631b18c2631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨968750000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULLLUUUUUU row1_ULUUUULUUUULULULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨843750000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e30c6363184c63631a0d628630b18c2631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨812500000,843750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad0d684d71a0d686b4271b8d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,968750000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULULLLUUUULU row1_ULUUUULUUUULULULLLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULULLLUUUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨812500000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULULLLUUUUU row1_ULUUUULUUUULULULLLUUUUL

end HeunSpectralTrees.Finite.High.Generated
