module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac62714c62717031a13188a0e563138a63138b818d098e04506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLLUU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad0d63084e063422c61630a7b0b8de506b153158c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLLUL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c604c622c6a6b1507031a114)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULULULLLLLUU row1_ULUUUULULULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04e22c626350638114c68634270318116b1531858c2831a9ac540a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULULULLLLLU row1_ULUUUULULULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULULULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULULULLLLU row1_ULUUUULULULLLLL

end HeunSpectralTrees.Finite.High.Generated
