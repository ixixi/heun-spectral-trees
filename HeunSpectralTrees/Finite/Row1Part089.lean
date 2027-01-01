module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLUUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ef2e37194e3719631b18ca0f797bca71b8cb1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLUUL : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c616b5a0c63631a635b5ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLUU : Verified 1 ⟨⟨1134765624,1139322916⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLULLLUUU row1_ULUUUULUUUULULUULLULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLUL : Verified 1 ⟨⟨1130208333,1134765624⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d630a0d630a630b18506d6a6b18506b18531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLULLLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨968750000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULUULLULLLUU row1_ULUUUULUUUULULUULLULLLUL

end HeunSpectralTrees.Finite.High.Generated
