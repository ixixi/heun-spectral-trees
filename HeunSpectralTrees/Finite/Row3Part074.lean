module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULULLULUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac630a0d7502c6a7138b630b81c0531c098e045863185358c29ac54c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLULUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae2f1a7d10e27536b18d16b18531858c29b5ad8c2c616884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLULU : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULULLULUU row3_UULULLULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULLULL : Verified 3 ⟨⟨886363636,954545454⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 10) (bits := 0x1e20e3713c2982f1171888785389f45be58e029c2c604c636b18422c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULLUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row3_UULULLULU row3_UULULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULULLL : Verified 3 ⟨⟨818181818,886363636⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c2c63ac14e16b8d8c6426b8c21f0532c76396b5ac31c21aca631d853a8b2)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
