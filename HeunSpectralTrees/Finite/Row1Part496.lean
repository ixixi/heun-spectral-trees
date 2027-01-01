module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ae3610c7027116381318d09b18c6884e87b0b1e98e422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x18c610e82e2719634388b1c09c458635b1858c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULLLUU row1_ULULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLUUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d604c6863a132d70863cb18c4426b1ac35858ac616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLUUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c7022d6b842631a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULULUULLLLUUU row1_ULULUULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616c79713c68b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULLLLUU row1_ULULUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c602c46318c29b1c49014)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULLLLU row1_ULULUULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULLLU row1_ULULUULLLL

end HeunSpectralTrees.Finite.High.Generated
