module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨687500000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d70b0c70b6b18584e7171b8c871b8cb1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,687500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6e30e363184c616308630b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUUULLLULUULUUU row1_ULUUUULUUULLLULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULUL : Verified 1 ⟨⟨1111979166,1121093749⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d7084d686b18422c616308630b1ac2630b18431858c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUULLLULUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,140625000⟩,⟨937500000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUULLLULUULUU row1_ULUUUULUUULLLULUULUL

end HeunSpectralTrees.Finite.High.Generated
