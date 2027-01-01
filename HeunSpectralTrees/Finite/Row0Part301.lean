module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLULUU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae610c7a63197b0b18d8c6504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLULUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c2d71b0a0e06b1426318d16b1843185c6f21318dc6c630884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLULU : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUULULLULUU row0_ULUULULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLULL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ac62a0c7182c6163038ca63435c613d8c688630b185b18a98c614c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUULULLUL : Verified 0 ⟨⟨1050000000,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUULULLULU row0_ULUULULLULL

end HeunSpectralTrees.Finite.High.Generated
