module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18f2c790c60630b4c63631a631b18d063185b18c2c318c2d8c616116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e32c7190c719638c84c63631863189b18c2c1631b18c318c2d8c6160a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULLLUU row1_ULUUUULLULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLLU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e32c7190c719638c84c6363186389b18c4c1631b18c318c4d8c6260a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLLL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c710c71638c84c626318631b1ac1631b18c31cd8c6260a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULULLLLU row1_ULUUUULLULULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,78125000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULULLLU row1_ULUUUULLULULLLL

end HeunSpectralTrees.Finite.High.Generated
