module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLUUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18d4c61630a0c61630a630b818504e2631506b18531858c2822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLUUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c5630a0d630a630b18504e263150631531858c2822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULLLUUU row2_UULUUULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a6c61630a7030b81c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614c61630a6c6263117031813818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULLLULUU row2_UULUUULUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c56c5630b4c61630b630b185a0c6b6b15a630b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULLLULU row2_UULUUULUULLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULLLUU row2_UULUUULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e0c682e263106b8814c7107131882638398c4116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e34c63631a0c63631a635b58c2d04c6a71b18d0713189b1898d4c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULLLLU row2_UULUUULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULLLU row2_UULUUULUULLLL

end HeunSpectralTrees.Finite.High.Generated
