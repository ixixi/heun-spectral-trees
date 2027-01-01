module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630e363184c616318631b18c22c616308630b1842630b18c318d8c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0d684c686b8c22d7086b18426b14358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUUULLLUU row3_UULUUULUUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLLU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c630c6163184d630862b18422c616308630b18426b1843158c6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLLL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684e063422d6286b84263031a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUUULLLLU row3_UULUUULUUUULLLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUUULLLU row3_UULUUULUUUULLLL

end HeunSpectralTrees.Finite.High.Generated
