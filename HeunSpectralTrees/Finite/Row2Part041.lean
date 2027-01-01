module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c616c62a71388b0f61630318ca63c318cbdc618e06504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e22e0634271b1a110e07016303180a6b8c31c0d35c61c0e06884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLUUUU row2_UULUUULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨109375000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac56c6263530c61630a71b8cb18d8c6504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,109375000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac616c6a6b18530c61630a70380b18d8d0504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLUULU row2_UULUUULLULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLULLUUU row2_UULUUULLULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614e070270318116c6270381163031a135e1af08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac614c616380a0c62631170380b1818d0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨78125000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLULLULUU row2_UULUUULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,78125000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae14c61630a6e170a631381c08b0c63116313188b73188b189c0e04584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLULU row2_UULUUULLULLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLULLU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLULLUU row2_UULUUULLULLUL

end HeunSpectralTrees.Finite.High.Generated
