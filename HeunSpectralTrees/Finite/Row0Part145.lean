module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULUUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e27163138884c617308730b9c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULUUL : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e71713884c626308730b9c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULUU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLLULUUU row0_ULUUUULUULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULUL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163086c63631062b18432c617388730b9c43630b18431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULU : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLULUU row0_ULUUUULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULLU : Verified 0 ⟨⟨1068750000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20e27106d686b432c626310630b984371b1883898c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULLL : Verified 0 ⟨⟨1050000000,1068750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d686c6063032d630862b18436b435a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLULL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLULLU row0_ULUUUULUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUL : Verified 0 ⟨⟨1050000000,1087500000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLLULU row0_ULUUUULUULLLULL

end HeunSpectralTrees.Finite.High.Generated
