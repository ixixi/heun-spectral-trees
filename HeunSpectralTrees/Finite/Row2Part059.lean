module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6e7130e3738982c630a63131898638d318d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c620e3638102e7086313818814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLLLUUUU row2_UULUULLLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac610c607318814d6348738b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLLLUUU row2_UULUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0d7084e8630b1ac22e1630875b18c2c170b8435c218c2c610ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLLLUU row2_UULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e0d78870b8427188b8c44318cc620502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLLLU row2_UULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULULUU : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 11) (bits := 0x1e84e26e272c62a730b18e9c442635ca116bc41c05388b0e271507032)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
