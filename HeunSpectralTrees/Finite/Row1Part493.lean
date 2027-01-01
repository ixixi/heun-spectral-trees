module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c6c5713886b1d434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLUULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18e84e22c63186314358a1a631e110c7426396318c3158f4f21318f0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLUULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,187500000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ac63610d631a86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,187500000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULLUULU row1_ULULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULLUUU row1_ULULUULLUUL

end HeunSpectralTrees.Finite.High.Generated
