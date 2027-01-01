module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c57b0a0e063422c617b0a71bcb18dc6506b153158c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c6a0c622d6a62b18507131a814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLULUUU row1_ULUUUULULULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4c5630a0e063422c5630a7b0b5ad06b53158c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c622c6a6b15071318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLULULU row1_ULUUUULULULLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULULLULUU row1_ULUUUULULULLULUL

end HeunSpectralTrees.Finite.High.Generated
