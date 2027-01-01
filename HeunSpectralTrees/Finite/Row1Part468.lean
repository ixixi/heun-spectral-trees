module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ad2c61630b70318594d630b630b9c431c418e05a6b5b5d418ac6a0d10)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
