module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e61713886c6271631b18c863138b1898c6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18ac610c563086c617308630b98434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULLLUUU row1_ULUUUULUULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c606d686b434d6286b14362b984315cc21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨140625000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULLLUU row1_ULUUUULUULULLLUL

end HeunSpectralTrees.Finite.High.Generated
