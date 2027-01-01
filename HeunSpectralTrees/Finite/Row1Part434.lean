module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1e4730263d388318c458c41328)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUULU : Verified 1 ⟨⟨1111979166,1130208333⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c61702e630b18814e60631342738b85c2831898c45cc716116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUULL : Verified 1 ⟨⟨1093750000,1111979166⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0d682c606b8414c616310630b1c41630b18431c5ce20a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULLUUUULU row1_ULUUULLULLUUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULLUUUUU row1_ULUUULLULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUULU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e631371311889a28)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUULLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d682c6171062b18814e263181163131a98d40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4e02c6063414c6311635c0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUULL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLULLUUULLU row1_ULUUULLULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLULLUUULU row1_ULUUULLULLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨93750000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLULLUUUU row1_ULUUULLULLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c6279a6389b188d2288)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLULLUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLULLUUU row1_ULUUULLULLUUL

end HeunSpectralTrees.Finite.High.Generated
