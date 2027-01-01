module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c2e0630b63194e271363196b184315cc21b1a18d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1cc2e27110e263107318816c617388738831c0b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ae610c7063816d6286b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLLLUULUU row2_UULUULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac6b0d63086b18434c6b634358a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLLUULU row2_UULUULLLLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLLUUU row2_UULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c6863414e2616b18431a0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0e02d630863416d6286b41630b1843158c20b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLLULUU row2_UULUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c632e0634371b1ac14f796381b18ca2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLLULU row2_UULUULLLLULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLLU : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLLUU row2_UULUULLLLUL

end HeunSpectralTrees.Finite.High.Generated
