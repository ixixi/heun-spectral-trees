module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUULU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684d630870b18426d63086b1842630b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUULL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604c6863426c6863426b435a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUULUULU row3_UULUUULLUUULUULL

end HeunSpectralTrees.Finite.High.Generated
