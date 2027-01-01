module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cd488c71631073188b98c443631398c4cb98c6264279c69c668a02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUUU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e054e0638830a0c7106)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUULUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e04c2d62a62b18d850638814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUULUL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c0c763184c7022c563631b1ca631bcb1a1c0d8c650631d3d8e814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUULU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULUULUU row1_ULUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUULL : Verified 1 ⟨⟨875000000,947916666⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e20c2c56c63a63b158d0738817138e830b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUUL : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULUULU row1_ULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULUU : Verified 1 ⟨⟨875000000,1020833333⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULUUU row1_ULUULUUL

end HeunSpectralTrees.Finite.High.Generated
