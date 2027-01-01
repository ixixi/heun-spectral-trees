module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cad5631c30a0f10616e272)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1af614e26363963b189c4c3a18ca0c57630b1b81858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULLUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac6c636b190c76397139b189cc84c636319630b1898e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULLUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e20f102f107116e26397130b62b1a1318a9bd8c698c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULLU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UULLUUULLUU row4_UULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULLL : Verified 4 ⟨⟨929687500,996093750⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c68630b4f6318426318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUULL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UULLUUULLU row4_UULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUUL : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUUULU row4_UULLUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULLUUU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULLUUUU row4_UULLUUUL

end HeunSpectralTrees.Finite.High.Generated
