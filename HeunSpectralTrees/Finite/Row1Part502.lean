module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULLL : Verified 1 ⟨⟨583333333,729166666⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 11) (bits := 0x18fb82f97f213e3098ef2c87c31b18d8c6e063298c2c612c31ea194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_L : Verified 1 ⟨⟨0,583333333⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 15) (bits := 0x18c71f1c221c878ee431c6384c658dec6c763031b8e58c3194d618c80)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
