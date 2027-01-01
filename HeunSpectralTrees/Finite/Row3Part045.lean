module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLUUU : Verified 3 ⟨⟨1039772726,1056818181⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae0d63086c686b8832d686b18436b1843158c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLUUL : Verified 3 ⟨⟨1022727272,1039772726⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c604c7022e86342638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLUU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLULULLUUU row3_UULUUULLULULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0c684c7036381a2e171870bac2635b1ac31ad8d6110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLULULLUU row3_UULUUULLULULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨93750000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c617030a6e071163031a0b63181b1818d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4e371a2e0702631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLULULLLU row3_UULUUULLULULLLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨62500000,125000000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULLULULLU row3_UULUUULLULULLL

end HeunSpectralTrees.Finite.High.Generated
