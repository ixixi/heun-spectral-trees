module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1cad5635c30a0f1506f072)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac7614c61636396b1b1a9c4c3a18ca0c57630b1b81858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULLUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c6363190c76397139b189c4c84c636319630b18d8e426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULLUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1e20f102f027116e26319630b1a13d8c68871358a8318c40b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUUULLUU row3_UULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULLL : Verified 3 ⟨⟨954545454,1022727272⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c68630b4d631c426318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUULL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row3_UULLUUULLU row3_UULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUUL : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUUULU row3_UULLUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUUU : Verified 3 ⟨⟨954545454,1090909091⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUUUU row3_UULLUUUL

end HeunSpectralTrees.Finite.High.Generated
