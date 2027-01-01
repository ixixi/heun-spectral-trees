module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e04c622c6a6b1507031a114c606b426318116b1853158c2831a9ac540a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622e263107138814e063026381163535a831898d40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLULULUU row2_UULUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c620c66311631886c7163886313188b1898c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4d620c6263502d62a6b8506b5358a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLULULLUU row2_UULUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac620d7102e616b507131a816c61630863131881738b1898c4439c5ac6140b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLULULLU row2_UULUULLULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLULULU row2_UULUULLULULL

end HeunSpectralTrees.Finite.High.Generated
