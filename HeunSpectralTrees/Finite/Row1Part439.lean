module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50c682c57186b8c14e3631871b8c1631b1ac3818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d7084d630870b8c22e16308630b184271b18c38d8c6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLUUULULUU row1_ULUUULLLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0e02c6863014d68634162b8c35c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULLL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c682d686b414d686b8816b1843185c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLUUULULLU row1_ULUUULLLUUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUULULU row1_ULUUULLLUUULULL

end HeunSpectralTrees.Finite.High.Generated
