module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUULUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨812500000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2e27110e2711631318886d6a6b506b5358a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUULUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,812500000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d6a0d6a6b1506c62635063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUULLLUULUU row0_ULUUUULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6263506e271071318832c6a7388738b9c4363131a831898d4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULLLUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULLLUULU row0_ULUUUULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
