module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e3586318c14d63de4278e116c63d84263ea1371d38996)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULLLU : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,125000000⟩,⟨375000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e32c7071b85ceb2190e370b5e586bcba9ad690d8c6e31a6432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULLLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,125000000⟩,⟨250000000,375000000⟩,⟨0,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c78590eb63de432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULLUULLLU row4_UULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUULLU row4_UULLUULLL

end HeunSpectralTrees.Finite.High.Generated
