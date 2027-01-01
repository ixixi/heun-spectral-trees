module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c7a2e3631a7bd10f7a63d1631b18d3d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUULUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e22c7a63110c627117bd318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLUULUU row1_ULUUUULUULULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e61713886e27163138887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLUULU row1_ULUUUULUULULLUULL

end HeunSpectralTrees.Finite.High.Generated
