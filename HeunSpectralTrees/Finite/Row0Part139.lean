module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c630263d10c63026311630318138d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c6263110c6263116315318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLLLUUU row0_ULUUUULUULULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c627110e271631318886c626311631318886313188b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLLLUU row0_ULUUUULUULULLLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e71713886e2716313888631388b1898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6173086e617388738b89c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLLLLU row0_ULUUUULUULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨125000000,140625000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLLLU row0_ULUUUULUULULLLLL

end HeunSpectralTrees.Finite.High.Generated
