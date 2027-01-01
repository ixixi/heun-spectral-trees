module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULUUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c790f797b8c84e7170b8506313188b1898d4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULUUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0e02c607016c6263116bd35e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨78125000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLULUUU row1_ULUUUULLULLLULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,78125000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c7014c62631063131c6814e638d1631318dec08a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULLULLLULUU row1_ULUUUULLULLLULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULLU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e22c63114c62363181a630b8831858d41a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULLL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c604c716b8504c627388738b89c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLULLU row1_ULUUUULLULLLULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULLLULU row1_ULUUUULLULLLULL

end HeunSpectralTrees.Finite.High.Generated
