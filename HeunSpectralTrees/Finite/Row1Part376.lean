module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2c6363190c6363196b9b1cc84d686b14362b1843185ac21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d6b0d6b631b8c84e063036b435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLULUUU row1_ULUUUULLULLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d62b4c631a2d62b635b5ac26313818d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLULUU row1_ULUUUULLULLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac2c6063014c606b427031a116c686b4263035a116b4358c2131a1ac6108b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c637194c562b0a63181318a8b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLULLU row1_ULUUUULLULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULLULU row1_ULUUUULLULLULL

end HeunSpectralTrees.Finite.High.Generated
