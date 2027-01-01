module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c5630a0f631a63d163b18d3d8e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c634c622f61631bca0c63631a631b18d1631b1818c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULULLUUUU row0_ULULUULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUULU : Verified 0 ⟨⟨937500000,975000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec634c636b5a0d6b631bca631bcb18d8c6504)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUULL : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e3794f61631bca0c63631a631b18d1631b1c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUUL : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row0_ULULUULULLUULU row0_ULULUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULULUULULLUU : Verified 0 ⟨⟨937500000,975000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULULUULULLUUU row0_ULULUULULLUUL

end HeunSpectralTrees.Finite.High.Generated
