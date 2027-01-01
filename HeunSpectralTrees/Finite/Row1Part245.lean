module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c627110e271631318886c63711631b18c86313188bde9ce6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c7a63d171b18d3dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLULL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e2c6263110c62631163d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLLULLULU row1_ULUUUULUULLLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLLULLUU row1_ULUUUULUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLLU : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173086e617388738b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e717138886e7171388871388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLLULLLU row1_ULUUUULUULLLULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLULLU row1_ULUUUULUULLLULLL

end HeunSpectralTrees.Finite.High.Generated
