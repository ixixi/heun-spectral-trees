module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6363194c63796313189b81c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLUUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4f2ea631507b1a814e063426318d17131a831a98c541b5e1ec6308a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLULLUUU row1_ULUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLULU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c7a2d71063817138835c40b4c61630b6343180b1c18c05a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2e363507038194c63630b185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULLULU row1_ULUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULLULLUU row1_ULUULLULLUL

end HeunSpectralTrees.Finite.High.Generated
