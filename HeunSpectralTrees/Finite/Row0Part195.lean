module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUULU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c61634a0d6308630b18422c63197bd80a63435a139c18c4590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUULL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d63084c63631a2c63638ca6b1431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULLULLUUUL : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULLULLUUULU row0_ULUUUULLULLUUULL

end HeunSpectralTrees.Finite.High.Generated
