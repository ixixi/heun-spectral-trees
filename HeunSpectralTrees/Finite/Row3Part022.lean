module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e04c622c606342630318110e06302638116bc35c6131818d0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c60701630380a0c617030a630380b1a18c0506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUULLLUU row3_UULUUULUUULLLUL

end HeunSpectralTrees.Finite.High.Generated
