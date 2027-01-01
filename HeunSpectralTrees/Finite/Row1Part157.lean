module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLLU : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622e2631363d10e71363d16313189b898c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c7363110c63631173189b1cc84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULULLL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,132812500⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUUULLLUULULLLU row1_ULUUUULUUUULLLUULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLUUU : Verified 1 ⟨⟨1102864583,1111979166⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3710f71631b18c84e61631b18c8631b8cb18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLUUL : Verified 1 ⟨⟨1093750000,1102864583⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac610c563084c56308630b98426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLUU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨132812500,140625000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUULLLUULLUUU row1_ULUUUULUUUULLLUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨132812500,140625000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d0d686d686b1434d6308630b184262b1843185c6e2130)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUULLLUULLU : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨132812500,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUULLLUULLUU row1_ULUUUULUUUULLLUULLUL

end HeunSpectralTrees.Finite.High.Generated
