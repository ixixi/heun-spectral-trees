module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULUU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c71371311a28e262162310b62310b51a85a6b5b5c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c63631a28c61630b630b1885a631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLULUU row1_ULUUUULUUUULULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULLU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨812500000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c627b0228c61630b638b898c45a630b1ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULLL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,812500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1e71a28c61630b630b185a71318502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLULL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULULLLULLU row1_ULUUUULUUUULULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULULLLUL : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULULLLULU row1_ULUUUULUUUULULLLULL

end HeunSpectralTrees.Finite.High.Generated
