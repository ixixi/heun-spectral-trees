module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLLUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6863022d78634262b8c3dc6116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLLUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c0c604c6063022c68630263431a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULUUULLLLUU row3_UULUUULUUULLLLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c604c7022c68634270318116c60630263431a116b8c3dc61358a1ac6108b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUULLLLU row3_UULUUULUUULLLLL

end HeunSpectralTrees.Finite.High.Generated
