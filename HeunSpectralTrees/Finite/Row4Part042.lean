module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLLUU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c686e7318832e06381638b185c0e02835c298d6c630b40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLLUL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626e7038132e07135c283631318c21ac610990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLLU : Verified 4 ⟨⟨996093750,1029296875⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLULLLUU row4_UULUUULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c0c702738c44385e3132102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLULLL : Verified 4 ⟨⟨996093750,1029296875⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLULLLU row4_UULUUULLULLLL

end HeunSpectralTrees.Finite.High.Generated
