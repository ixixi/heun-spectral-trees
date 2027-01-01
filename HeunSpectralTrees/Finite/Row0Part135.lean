module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c71a63d10c7a631171b18d31e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e22c6263110c62711631318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLUULUU row0_ULUUUULUULULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e2710e71713886e271163131888631388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLUULU row0_ULUUUULUULULLUULL

end HeunSpectralTrees.Finite.High.Generated
