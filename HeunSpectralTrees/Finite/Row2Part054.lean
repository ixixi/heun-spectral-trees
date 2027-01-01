module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c6228e363181971b188ca63138dc6882e311463189b1988c44cb8d8c626414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUULU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2c0c630b6318982c6270b5363131858c2996331188b11889ad0d684582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e0e170a71b8d02c62711630b185063531a8b1818c0588c682832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLULLUULU row2_UULUULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLULLUUU row2_UULUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2c620d70738b5a832e1706331c5b18e2c14c4731c5b18cc16231c2dc60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLULLUU row2_UULUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6270a288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLULLU row2_UULUULLULLL

end HeunSpectralTrees.Finite.High.Generated
