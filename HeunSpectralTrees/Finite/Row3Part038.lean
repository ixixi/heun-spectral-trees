module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULULUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e27116c6a630b81c0530c626b5070b1853185c0e02832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULULUL : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc6a6c6270b18530c6263106b531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULULU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLUUULULUU row3_UULUUULLUUULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULULL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4e170a0c62630318132c70b6b18586b1883189ad4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUULULU row3_UULUUULLUUULULL

end HeunSpectralTrees.Finite.High.Generated
