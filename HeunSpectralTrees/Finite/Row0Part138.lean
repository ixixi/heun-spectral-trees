module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c627110c6271631318886c626311631318886313188b1e98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLUUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e6173886e27163138887138b189c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLUU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULLLUUU row0_ULUUUULUULULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d6286c616308630b98434c617308630b9843738b9c439c5c4e21a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULLLU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨140625000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULULLLUU row0_ULUUUULUULULLLUL

end HeunSpectralTrees.Finite.High.Generated
