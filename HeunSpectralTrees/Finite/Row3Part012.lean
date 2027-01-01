module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUULU : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f0f6b184e87436b1b1c5c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUULL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c63630b8584e074370b85b58c29ce22c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLLULUULU row3_UUULLLULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1d6e171b1c2c863cb18d69e14c78426434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6d6b5a0c71630b7b18d31898c4c84c71631b1e88731cb189c4e6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac70a0d6b886e6396313d8e88630b898c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLULLUUU row3_UUULLLULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLUL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e8630b4f6b58c27b1c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row3_UUULLLULLUU row3_UUULLLULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULLL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac6b635b58e2c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row3_UUULLLULLU row3_UUULLLULLL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLLU : Verified 3 ⟨⟨818181818,954545454⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18e16f970b718d3d8c708b89aea0584c6a6b5b1c45ad06)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLLL : Verified 3 ⟨⟨818181818,954545454⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ec763b18dac84d631e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLLL : Verified 3 ⟨⟨818181818,954545454⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UUULLLLU row3_UUULLLLL

end HeunSpectralTrees.Finite.High.Generated
