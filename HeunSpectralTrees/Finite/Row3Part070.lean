module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLUUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c63794c6162b638388b189c5a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ee2e07174388b4e871163184388b7318835c40b89ad41cc6205a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLUU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULUULLLLUUU row3_UULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLULU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae10c616b484c6270388a2e07116b8831c0a630b1a1c4516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLULL : Verified 3 ⟨⟨954545454,988636363⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d6c61630b4c63630b15a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULUULLLLULU row3_UULUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLLLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULLLLUU row3_UULUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
