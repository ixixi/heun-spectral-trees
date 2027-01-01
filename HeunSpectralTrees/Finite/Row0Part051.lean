module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c602c616e71073881630b0c617388630b71388b89c44318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUUUL : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c6c61630c617630b182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UULLUULUUU : Verified 0 ⟨⟨825000000,900000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_UULLUULUUUU row0_UULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
