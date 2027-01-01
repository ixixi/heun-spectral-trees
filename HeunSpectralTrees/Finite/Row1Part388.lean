module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ae2610e0616b8838084)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20e02c6263506b8814e0631c2638116b153185ec2831898f40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULLUUU row1_ULUUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c2e7063014d7063197131a8398e0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4d631a0e263102c63631a631b5ad063d3d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e20c702c6a6b18d071318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULUULLULLU row1_ULUUULUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULUULLULU row1_ULUUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULUULLUU row1_ULUUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18ad6e26162b0e2617030b63813188b189c4584c6870362b1b89858ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULUULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULUULLU row1_ULUUULUULLL

end HeunSpectralTrees.Finite.High.Generated
