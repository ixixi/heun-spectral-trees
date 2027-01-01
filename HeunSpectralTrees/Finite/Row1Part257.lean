module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c617b0a0e263502f7a63d1631b18d3d8c6886b15315ec2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0c622e27163138887131a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULUUU row1_ULUUUULULUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c617b0a0e063422f617bca631bcb18d8c6506b15315ec2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0c622d62a62b18507131a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULUULULULU row1_ULUUUULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULUULULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULUULULUU row1_ULUUUULULUULULUL

end HeunSpectralTrees.Finite.High.Generated
