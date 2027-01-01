module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0e263502c617030a7030b1a18c6506b153158c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac54c5630a0c6263d02c61630a71b0b181e5062b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUUUULU row1_ULUUULLLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6d630b0d630b6b18584c6b6b586b5b58c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c6b0c6b6b584d6318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLUUULUUUUU row1_ULUUULLLUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c602d631063414e263106b88163135ac38d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUULUUUU row1_ULUUULLLUUULUUUL

end HeunSpectralTrees.Finite.High.Generated
