module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e30c782c626b185071318c2814c75063531858c2826318c31a98ac614116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLLLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨78125000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c630d73886c626b185063531858c2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLLLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,78125000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6c61738b0c62635363131898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLLLU row2_UULUUULLULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLLU row2_UULUUULLULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 12) (bits := 0x1f31c45b98c622d3898e602dc2c71381691428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c2c7014e17ca0e36381971b1c0ca70b18d05b858c0c7082d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLUUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e14e170a0c70b6385a63185b18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨31250000,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLLLUUU row2_UULUUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,31250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18e7102f210)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLLLUU row2_UULUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLLUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e2e20c626399631398c4582e1631071b1c4cb858c682c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLLUL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2c610e17084eb6b189863185b98c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLLLLUU row2_UULUUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ce0622c6a40)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLLLLU row2_UULUUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLLLU row2_UULUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLLU row2_UULUUULLLL

end HeunSpectralTrees.Finite.High.Generated
