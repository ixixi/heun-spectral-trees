module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1cc620e82c626b1506b8814e6310711630b89c431c40a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLUL : Verified 3 ⟨⟨954545454,988636363⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c2c707014e263427116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUULLUU row3_UULUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLLUU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d62a0e271631318884c6a62b1507138b1898c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLLUL : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce2c6263110e2716381318886c626313631318996313188b818c098e04584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLLU : Verified 3 ⟨⟨988636363,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUULLLUU row3_UULUUULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLLL : Verified 3 ⟨⟨954545454,988636363⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac610d63086c6363197389b9cc84c7106b18426314358c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUULLLU row3_UULUUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULUULLU row3_UULUUULUULLL

end HeunSpectralTrees.Finite.High.Generated
