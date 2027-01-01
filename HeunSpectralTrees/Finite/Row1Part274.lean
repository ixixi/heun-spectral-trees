module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ee34f7a2e3631a71b8d10c617bca71b8d3dc6882)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLLUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614f6171bca0c5630a630bde502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLLU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLULLLUU row1_ULUUUULULULLULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLLL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad4d630a0c6a6b1502c626311631318886b1531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLULLLU row1_ULUUUULULULLULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c57b084c6063017bc3180a0c606342630b18c0d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c684c622c61630a6318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLLUUUU row1_ULUUUULULULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c563084e063422e3628631b1842634318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUULL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,562500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0c684c622c616b42638110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULULULLLUULU row1_ULUUUULULULLLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULULLLUUU row1_ULUUUULULULLLUUL

end HeunSpectralTrees.Finite.High.Generated
