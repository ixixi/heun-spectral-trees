module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLUUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac614c6163bca0c62a62b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLUUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c76394c616b631b18ca0c63630b1a630b1b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULULLUUU row2_UULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1d4c631a0ea631d02c6342638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULULLUU row2_UULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2c6863014d63086341630b984358c20a0c617030a703cb5e18d0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLULU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c6063194c6863197b18c318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c72c6863414d7186341631b1843d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULLLULU row2_UULUULULLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULULLLUU row2_UULUULULLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c610c6170318c84c6862b18422c62862b8184270358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULULLLU row2_UULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULULLU row2_UULUULULLL

end HeunSpectralTrees.Finite.High.Generated
