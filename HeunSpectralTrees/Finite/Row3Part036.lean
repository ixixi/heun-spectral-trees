module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c626e6231132e7590c713437311889963138c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUUUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18d4d70a0c61630a630b8d8506d6a630b1850630b18531858c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUUUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c620c6a6b506c6863426b435c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUULUUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUULUUUU row3_UULUUULLUUULUUUL

end HeunSpectralTrees.Finite.High.Generated
