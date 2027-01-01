module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e371a2c710e36311970b1c25a63cb1e502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ce4e371a2e63110c6313631318997b18c8639b19ac0cbdc6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLULULUU row4_UULUUULLULULUL

end HeunSpectralTrees.Finite.High.Generated
