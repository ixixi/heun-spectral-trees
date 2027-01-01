module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c63032c686318194e6310635c197138c318e0ca0)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
