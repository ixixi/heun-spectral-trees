module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULLU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e04c63631a2e1630a635b1ad0635b1ac31ad8e16116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULLL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e371a2c6863426381b18c0d16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULUULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLULUULLU row3_UULUUULLULUULLL

end HeunSpectralTrees.Finite.High.Generated
