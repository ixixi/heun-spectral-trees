module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4e2710c636b182c6279631318c86b5b5ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c6a0f63182e717b88631b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLUULUUU row0_ULUUUULUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d7130c636b582c562b630b18586b5b5ac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6b0c763182d6b6b58631b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLUULULU row0_ULUUUULUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULLUULUU row0_ULUUUULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULLU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c620d702c763106b416c626350631b18c163131a83d8c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULLL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c632d6863016c6363106b8171318835a0b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLUULLU row0_ULUUUULUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLUULU row0_ULUUUULUULLUULL

end HeunSpectralTrees.Finite.High.Generated
