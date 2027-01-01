module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f4c72ea7b18d07398c14c6163431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUULU : Verified 3 ⟨⟨886363636,954545454⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e22e616c6370315a631d38990e2711630b1d8e5062b9c432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUULL : Verified 3 ⟨⟨886363636,954545454⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6d6b584d638507432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row3_UULULLUULU row3_UULULLUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULULLUUU row3_UULULLUUL

end HeunSpectralTrees.Finite.High.Generated
