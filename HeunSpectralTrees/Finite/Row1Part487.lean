module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18e054e256e0563b1d84380a718e130b0c71072)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x18c2f63186394d63863962b15b18a9cac31a18ca0c62a62b63b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUULLU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d63084c630a6c6163c31e0a62b181c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUULLL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ad6c76b587038194e0703631971318c283898c541bdc418c610ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUUULLU row1_ULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUUULU row1_ULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUUUU row1_ULULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULUUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨250000000,500000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1f0c2c631a639638185318a9b98c84)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
