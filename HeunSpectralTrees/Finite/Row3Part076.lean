module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ed637131b884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c6e287434e2732d628630b631b0b18984318d8c418c05a631a131c0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ec631a0e382)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULUUUULU row3_UULLUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULUUUUU row3_UULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae3a0c6371638138b898584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULLUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac50e61713084d628631b0b189c426e06b14270358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e84c71426f027132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULLU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULLUULUUULLUU row3_UULLUULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULLL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c2f57031b1ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULLUULUUULLU row3_UULLUULUUULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULLUULUUULU row3_UULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULLUULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULLUULUUUU row3_UULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
