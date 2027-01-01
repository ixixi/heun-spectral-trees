module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1d0c762b187814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c2e0616c6263107318c1630b18431e0b4c7030a6318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUULUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c56c71070163184380b4f4278132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULLUULUUUULUU row2_UULLUULUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c634c631a0c6382)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULUUUULU row2_UULLUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULUUUUU row2_UULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1af50e2637163813c09b98c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac50e2616313084d62863130b189c4426e06b142703158a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULLUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0d63084c6862b898426c74263a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULLUULUUULLUU row2_UULLUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULLL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1e34e2c631a71d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULUUULLU row2_UULLUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULUUULU row2_UULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULUUUU row2_UULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
