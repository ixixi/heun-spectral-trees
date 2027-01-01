module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc2e710e27163138884e26310730b98422c617308738b89c426b883158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610d702e61738863b18414c5628630b9842634358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULUULUUU row0_ULUUUULUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20d686c627132c62635071318436b831a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c606c632d7106b4363038194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULUULULU row0_ULUUUULUULUULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULUULUU row0_ULUUUULUULUULUL

end HeunSpectralTrees.Finite.High.Generated
