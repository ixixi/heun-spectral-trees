module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULUU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c0c62682c62706313816c6268631381631388318c098c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULUL : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c42e60713016c473017130318980b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULU : Verified 1 ⟨⟨1139322916,1148437500⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLLLULUU row1_ULUUUULUUUULULLLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULLU : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e26c622e2631371318990e63137318996313189b1898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULLL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c622c61638b0c61630b630b9c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLULL : Verified 1 ⟨⟨1130208333,1139322916⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLLLULLU row1_ULUUUULUUUULULLLLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLLLUL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨125000000,132812500⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULULLLLLULU row1_ULUUUULUUUULULLLLLULL

end HeunSpectralTrees.Finite.High.Generated
