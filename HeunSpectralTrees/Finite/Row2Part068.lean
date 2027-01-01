module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ac562b0d617c318cbd8486be18c6438a0b4c6b54278a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLULUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1f0c632c61630b2c6b75389c45863a8358c614196318c31c60b5c5418c630590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLULUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac2f1863196b1590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLULU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULLUULLULUU row2_UULLUULLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1e14ea40d703a0a63c60b89c18d6e2638530502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULLULU row2_UULLUULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULLUU row2_UULLUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c0c2c56b18586b1ac14e28630b158c2d8c642635ec2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e10f09718e02c84e16b585875b1acb81d05c0e82d6b482c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUULLLU row2_UULLUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUULL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUULLU row2_UULLUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLULU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c630c632e287016e056)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLULLU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x18e00c562b0b2c6162b2e14471bac381ec2e3790997030ba185ba1d0de590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLULLL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨0,250000000⟩,⟨0,125000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x1e00c61632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLULL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULLULLU row2_UULLULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLULU row2_UULLULL

end HeunSpectralTrees.Finite.High.Generated
