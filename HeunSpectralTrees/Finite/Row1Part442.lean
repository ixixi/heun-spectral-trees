module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0e04c6063022c606302630318110c607016303180a631b18cb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c7014e063016303180a0c617030a70380b18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUULULUU row1_ULUUULLLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac614c61630a0d630a630b18502c62631163131888630b18531858c2814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUULULU row1_ULUUULLLUULULL

end HeunSpectralTrees.Finite.High.Generated
