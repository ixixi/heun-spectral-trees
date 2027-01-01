module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_ULU : Verified 4 ⟨⟨531250000,796875000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 13) (bits := 0x1c2c631ca0c6c771c31963b818dcb58e029ade2d70a0c7016d6427130b0e06)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_ULL : Verified 4 ⟨⟨531250000,796875000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18e072c7b97cbf909c6d6c56435dac794c5618aca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UL : Verified 4 ⟨⟨531250000,796875000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row4_ULU row4_ULL

set_option maxHeartbeats 20000000 in
theorem row4_L : Verified 4 ⟨⟨0,531250000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 5) (bits := 0x18c7080)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
