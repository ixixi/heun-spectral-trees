module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c70a2c6271b8d10e1630a630b18d170b85318d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUUUL : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c626318510c70a631516318131818c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLLUUUUUU row1_ULUUUULLULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20d702e263107318816e27116313188863131c0831898c6140b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLUUUUU row1_ULUUUULLULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUULU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610e717318886c6170863188b18c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUULL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c6163086c616308630b1c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLUUULU row1_ULUUUULLULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULLLUUUU row1_ULUUUULLULLLUUUL

end HeunSpectralTrees.Finite.High.Generated
