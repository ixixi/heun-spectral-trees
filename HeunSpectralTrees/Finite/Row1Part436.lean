module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨218750000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c63614c6379631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,218750000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c632f71863194e363186319631b1ac3d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLUUUUUUUU row1_ULUUULLLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c60614c68796b8c318ca0d630862bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUUUUUU row1_ULUUULLLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6e32d6863194d718631971b8c318ca0f61631bca631bcb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e3614c6379631b18ca0f630a630bd8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUUUULU row1_ULUUULLLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUUUUUU row1_ULUUULLLUUUUUL

end HeunSpectralTrees.Finite.High.Generated
