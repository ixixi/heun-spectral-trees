module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULULLUUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c72c637b18d0731c14c57431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULLUUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac6d6b584d63507432e27163185318887318831c40b738b1858c2835cc2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULLUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULULLUUU row4_UULULLUUL

end HeunSpectralTrees.Finite.High.Generated
