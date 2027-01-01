module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e788b63131cc05a70b853189cc0e36045a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨46875000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c7014c60630163035c40a6c621630a63039c0b1818c4e30530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,46875000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18e32c7194e71b8d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLLLLULUU row1_ULUUUULLLLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e16c7194c6278ca0d630a630b81c05363131c05b1858c0c702d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLLLLULU row1_ULUUUULLLLLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨31250000,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLLLLUU row1_ULUUUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,31250000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c626312428)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLLLLU row1_ULUUUULLLLLL

end HeunSpectralTrees.Finite.High.Generated
