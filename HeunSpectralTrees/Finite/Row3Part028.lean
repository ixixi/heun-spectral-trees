module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610e261713084c60617130b898426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c6a0e263102c6063026310631318814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c6263106311730318884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULULUULLULU row3_UULUUULULUULLULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULUULLUU row3_UULUUULULUULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614e261634388a0d630a63130b1c1c4506e56b15062b18a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULULUULLU row3_UULUUULULUULLL

end HeunSpectralTrees.Finite.High.Generated
