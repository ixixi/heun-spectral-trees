module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3790f71631b8c84c617388730b8de422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c610c6163084d6308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLLULUUUUUU row1_ULUUUULUUULLLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c686b422d6308630b18426b143158c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLULUUUUU row1_ULUUUULUUULLLULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c686b1422c616308630b98426b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUULL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c684c686b1426e0630263435a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,937500000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLULUUULU row1_ULUUUULUUULLLULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUULLLULUUUU row1_ULUUUULUUULLLULUUUL

end HeunSpectralTrees.Finite.High.Generated
