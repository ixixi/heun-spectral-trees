module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨187500000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c57030a0d630a631a1318886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,187500000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c604c622e06b142638116c47016b031a0a6b83185c4131a18ac6108b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULULULUU row1_ULULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨250000000,375000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e2616c630a6318530c6b6b1ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULULULU row1_ULULUULULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c72288d710630bc42630b84389c458c6221378d8e268a02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c6227035c132e389140)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨375000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULULUULULLUUU row1_ULULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨250000000,375000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f014c6a20e244631c0d3c49016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨62500000,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULULUULULLUU row1_ULULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,62500000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 1) (bits := 0x1)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULULUULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULULUULULLU row1_ULULUULULLL

end HeunSpectralTrees.Finite.High.Generated
