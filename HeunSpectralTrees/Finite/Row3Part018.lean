module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLUUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac50e363184c6063422d62863b18c263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLUUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c684c7022c60634263116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUUULLUUU row3_UULUUULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c622c6863427038110c702631163431a131c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUUULLUU row3_UULUUULUUUULLUL

end HeunSpectralTrees.Finite.High.Generated
