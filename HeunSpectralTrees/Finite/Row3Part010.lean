module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e2d6c627b1d173188b0c6163633188b18584d630b1863426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6e71634b0c7163b9c84d63887426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLUUUUUU row3_UUULLLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ee84c6386318422c6263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row3_UUULLLUUUUU row3_UUULLLUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUULU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨187500000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ceb63b98ca0ea78bc5b5ce21ac62d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨125000000,187500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac70b2c639638b1c5b858e909ad70a0c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLLUUULU row3_UUULLLUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLLUUUU row3_UUULLLUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUULU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac74c70a732c6308630b6b1b185ac26b9c4431c21b85cc621d0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18eb584e37b1c69e2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLLUULU row3_UUULLLUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLUUU row3_UUULLLUUL

end HeunSpectralTrees.Finite.High.Generated
