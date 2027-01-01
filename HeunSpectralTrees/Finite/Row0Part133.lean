module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c563086e617388630b98434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e6173886e27163138887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULULULUUU row0_ULUUUULUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163086e617388730b9c434d6286b143630b1843158c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULULUU row0_ULUUUULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae20d6286c6863432c617308630b98436b14358a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c686e07032c563086b14363431a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULULLU row0_ULUUUULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULULU row0_ULUUUULUULULULL

end HeunSpectralTrees.Finite.High.Generated
