module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULLU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d7184d63086b18422c616358630b5c2c2630b1843185c6e2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684c6063422d630862b18426b4358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLULUULLU row1_ULUUUULUUULLLULUULLL

end HeunSpectralTrees.Finite.High.Generated
