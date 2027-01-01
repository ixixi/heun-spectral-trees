module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e02c6063014c60630163031a0a0c61630380a631b80b18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c61630a0c5630a630b18502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULULLLUU row1_ULUUULLULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d630a0c606b1422c61630a630b81c0506b143185c4c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULULLLU row1_ULUUULLULULLLL

end HeunSpectralTrees.Finite.High.Generated
