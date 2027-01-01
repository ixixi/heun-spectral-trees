module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6f2c6363194c636319631b18ca0c62a6b1536b1853158c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c614c617bca0e2713631b18d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULULULLLUULUUU row0_ULULULLLUULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULUL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614c5630a0d6b7138982c6171bca7bcb18d8c65063131a9b1a98d4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULU : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLUULUU row0_ULULULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULLU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae34e3631a0d713738982c63635a635b18c2d063131a9b1898d4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULLL : Verified 0 ⟨⟨900000000,937500000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c71a0c6363582e2631363131a98713189b898c4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUULL : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULULULLLUULLU row0_ULULULLLUULLL

set_option maxHeartbeats 20000000 in
theorem row0_ULULULLLUUL : Verified 0 ⟨⟨900000000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULULULLLUULU row0_ULULULLLUULL

end HeunSpectralTrees.Finite.High.Generated
