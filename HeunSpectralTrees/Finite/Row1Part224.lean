module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨812500000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c6063426c70270318132c6063426b4358c21363031a131a1ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨750000000,812500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c63631a2c63037031a1a6381b818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLLLUUUU row1_ULUUUULUUULLLLLUUUL

end HeunSpectralTrees.Finite.High.Generated
