module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d63086c606b18432c68630b184363431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c6063014c686b4263435a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLLLUUUUUU row1_ULUUULLLLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c6343635a1a2e371a635a1b1ac0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLLLUUUUU row1_ULUUULLLLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac614c6170380a0c6170380a630388b5a18d0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c682c6236b18414c63899731ac0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLLLUUULU row1_ULUUULLLLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLLLUUUU row1_ULUUULLLLLUUUL

end HeunSpectralTrees.Finite.High.Generated
