module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c7363110c636319713189b9c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLUUL : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e2c6363190c636319631b18c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULLLUUU row1_ULUUUULUUUULLLUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173084c617308730b189c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,132812500⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUULLLUU row1_ULUUUULUUUULLLUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d63084d630862b18426c617308630b189c42630b89c4389c58c4c622130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,132812500⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULLLU row1_ULUUUULUUUULLLUULLLL

end HeunSpectralTrees.Finite.High.Generated
