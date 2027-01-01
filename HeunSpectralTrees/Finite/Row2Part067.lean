module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e271ad328c60630b1ac2630b8dc618f0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULULL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2c7014c6b1422c61634318c60a7be1c6516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULLUULUULULU row2_UULLUULUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1f1b8dc691428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec7610c631a63196381388b1c09c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1aea0e06b1426c702638132c62a63185063431858c2137035a1381ac50990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6f2c631a78d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULULUULU row2_UULLUULULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULULUUU row2_UULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e02c6863416c686b881713a8389d40b0c61730b71388b189c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18d6c61630b0f6b1582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULULULU row2_UULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULULUU row2_UULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c4e30a2e7b8d10c563506b0b5c0c2832e3114638531c2835a18e02e10990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e20c63432e46303185c4190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULULLUUU row2_UULLUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c630278116c711712318c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULULLUU row2_UULLUULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1e312288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULULLU row2_UULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULULU row2_UULLUULULL

end HeunSpectralTrees.Finite.High.Generated
