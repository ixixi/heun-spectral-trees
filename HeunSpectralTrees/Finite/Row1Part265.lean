module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec2c63794c6371970381b18ca0c5630a630bd8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLUUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,562500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac610c6171b084c686b1422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULUULLLLUUU row1_ULUUUULULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684c7022d62a62b18507431a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULLLLUU row1_ULUUUULULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac50c57b084e86b1422c6171bca631bcb18d8c6506b153185ec2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684c622d6a62b18507031a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULLLLLU row1_ULUUUULULUULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUULLLLU row1_ULUUUULULUULLLLL

end HeunSpectralTrees.Finite.High.Generated
