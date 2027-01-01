module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULUU : Verified 3 ⟨⟨818181818,954545454⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c622c706318816343180a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULUUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c2c620c76313182)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULUUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c626c68634263132c616363431a6b8435c213181c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLULULUUU row3_UUULLULULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c74c770b1a0c70271370b5c2131c2982d631063b1898c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULU : Verified 3 ⟨⟨886363636,954545454⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLULULUU row3_UUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULULL : Verified 3 ⟨⟨818181818,886363636⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f0f73182c7703197131b5c41c4c84c70170380a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULUL : Verified 3 ⟨⟨818181818,954545454⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row3_UUULLULULU row3_UUULLULULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULU : Verified 3 ⟨⟨818181818,954545454⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLULUU row3_UUULLULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULLUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1d0e82d6308631414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULLUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ee26b0e263850638832c626b6b185318986b8535b1858c298c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULLU : Verified 3 ⟨⟨886363636,954545454⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLULLUU row3_UUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULLL : Verified 3 ⟨⟨818181818,886363636⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ec632c63863b85c14e27116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLULL : Verified 3 ⟨⟨818181818,954545454⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UUULLULLU row3_UUULLULLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUL : Verified 3 ⟨⟨818181818,954545454⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLULU row3_UUULLULL

end HeunSpectralTrees.Finite.High.Generated
