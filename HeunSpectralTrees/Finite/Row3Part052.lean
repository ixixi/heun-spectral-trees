module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULUUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e0e22e631063014e063026311631318839c0a0e262862b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULUUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ce0c602e2631063814c617030a2c6263106311631318839c0a63130b1818510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULUULUUU row3_UULUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4e2610e26163138884e0638822)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c5630a0c62716381318884c6310631398422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row3_UULUULUULULU row3_UULUULUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUULUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULUULUU row3_UULUULUULUL

end HeunSpectralTrees.Finite.High.Generated
