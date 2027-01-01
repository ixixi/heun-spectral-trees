module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULUU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac610d7102c616308630b18414c61738862b1841738b89c443185ce20a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e710c7171318884c617388738b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULULL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ac610e163084d6308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULUL : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLLUULULU row2_UULUULLLUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULU : Verified 2 ⟨⟨1019531250,1054687500⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLUULUU row2_UULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULLU : Verified 2 ⟨⟨984375000,1019531250⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0e02c6863414c686b1842634358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULLL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0d684d6308630b18426c686b426b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUULL : Verified 2 ⟨⟨984375000,1019531250⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLLUULLU row2_UULUULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLLUUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLLUULU row2_UULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
