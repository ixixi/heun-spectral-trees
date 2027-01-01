module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLUUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1af4c63631a0c626bd02c6263136b15318a98739b1898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLUUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ec620d782c626bd063b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLUU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨203125000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUUULLLUUU row1_ULUUUULUUUUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLULUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,203125000⟩,⟨937500000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614c5630a6c6170380a70318131c08b0c62a63153630b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLULUL : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,203125000⟩,⟨875000000,937500000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c6a6c5630a62b18530c63631a631531a982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUUULLLULUU row1_ULUUUULUUUUULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f4c6263130c626bd02c62631363531a986bd31898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,203125000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUUUUULLLULU row1_ULUUUULUUUUULLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUUULLLUU row1_ULUUUULUUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨203125000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c2c7063014e710638163131e8398c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,203125000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce20c702c6263d07318814c6a7b18d07131a817b18d31a98d4c31e9ec6340a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUUUUULLLLU row1_ULUUUULUUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUUUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨187500000,218750000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUUUUULLLU row1_ULUUUULUUUUULLLL

end HeunSpectralTrees.Finite.High.Generated
