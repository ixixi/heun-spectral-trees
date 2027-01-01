module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c4c63110c7196398c40a63188b898c626431c65c0c63132102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUULUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c54e26e06162b7030b81a0c573087030b630318139c0b1898584)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
