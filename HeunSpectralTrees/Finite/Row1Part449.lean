module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0e02d6863414d63086341630b1843898c40a0c617030a7130b5c18d0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c607014c6070163431a0a0c5630a630b181c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLLUULUUU row1_ULUUULLLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0e06b1422d630a630b1a1c450634358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLUULUU row1_ULUUULLLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0c686b1422c5630a630b81850634358c2116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c6a0e263506c687b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLUULLU row1_ULUUULLLLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLLUULU row1_ULUUULLLLUULL

end HeunSpectralTrees.Finite.High.Generated
