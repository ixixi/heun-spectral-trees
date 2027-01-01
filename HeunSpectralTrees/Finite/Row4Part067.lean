module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULULLULUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac630a0c7502c6a630b630b81c0531c098e045863185358c29ac54c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULLULUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d2f1a7d10e27536b18d16b18531858c29b18c29ac614c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULLULU : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row4_UULULLULUU row4_UULULLULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULLULL : Verified 4 ⟨⟨863281250,929687500⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e20e3713c2982e171888785389f45b858c6029c2c604c636b18422c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULLUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row4_UULULLULU row4_UULULLULL

set_option maxHeartbeats 20000000 in
theorem row4_UULULLL : Verified 4 ⟨⟨796875000,863281250⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac7ac14e16bd8c6426bc21f0532c763b5ac263b1c21ad1631d85388b2)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
