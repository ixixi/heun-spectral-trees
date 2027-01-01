module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ad4c61630a0c6a62b18502c61630a630b818506b1531858c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d630a0e263502c6a630b185071358a816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUULLULUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row3_UULUULLULUULLU row3_UULUULLULUULLL

end HeunSpectralTrees.Finite.High.Generated
