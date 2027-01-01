module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6c2e37194c63719631b18ca0c637bca7bcb8dc6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c6171bca0f631a631b1ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUULUUUU row1_ULUUULLLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0d71a71b18d02c61630a630b1850631b18d318d8c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUULUUU row1_ULUUULLLUULUUL

end HeunSpectralTrees.Finite.High.Generated
