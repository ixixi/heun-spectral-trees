module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e07034c63631a2e0630363431a1a631b81c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec634c7a2c63631a7b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULULLUUUU row1_ULUUUULULUULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2c7a7110c7a63117b18d3de884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨140625000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULLUUU row1_ULUUUULULUULULLUUL

end HeunSpectralTrees.Finite.High.Generated
