module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d690f797bc84c617bca0c616b487bcbde42630bde502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e10c6163084c63631a0c616308631b18c2631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨906250000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLLLULUU row1_ULUUUULUUUULULUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULLU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨906250000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d0c6163084c61630a0c6168630b1842630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULLL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨875000000,906250000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ad0d684d6a0d686b426b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLULL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,906250000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULUULLLLULLU row1_ULUUUULUUUULULUULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULUULLLLUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULUULLLLULU row1_ULUUUULUUUULULUULLLLULL

end HeunSpectralTrees.Finite.High.Generated
