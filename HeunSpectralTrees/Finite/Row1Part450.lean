module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c622c6063427031a114c7026311634358c213818d08a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d70a0c6a6b1502c61630a630b18506b18531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c620c7022c6a6b18507031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLULULU row1_ULUUULLLLULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLLULUU row1_ULUUULLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c2e2616e710738816318131c08b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22c70263116e26310713881635358c283898d40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLLULLU row1_ULUUULLLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLLULU row1_ULUUULLLLULL

end HeunSpectralTrees.Finite.High.Generated
