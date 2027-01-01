module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLLUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c2c638c1631c60a2c6388163138dc68b818d098c686c63434410)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
