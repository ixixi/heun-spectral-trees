module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18e2148f0a7ca078531c831c69c4c630a60bc4c71345022)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
