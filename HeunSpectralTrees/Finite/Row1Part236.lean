module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULLUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634f71a2c63631a631b18d10c63631a71b18d16315b818c0d318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULLUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622e3631a7b8d10f631a63d1631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLULLUU row1_ULUUUULUULULLULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c627110e271631318886c62631163d318886313188bd8c698f4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLULLU row1_ULUUUULUULULLULLL

end HeunSpectralTrees.Finite.High.Generated
