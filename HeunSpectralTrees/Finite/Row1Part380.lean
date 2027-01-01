module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4c630e263102c63631863131c4c14c62719631318c8635b1acb5c4dae26422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLUUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e0c702e631071318814c69738871b8cb18d8c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLULLLLUUU row1_ULUUUULLULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae10c6163084e16308630b9c422c616388638b1c442638b9c439e5c6e32110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULLLLUU row1_ULUUUULLULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2e07014c6063016b835c40a0c6170380a630b185b9c5c4e32102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c684c616b422d686b18426b431858c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨500000000,625000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLULLLLLU row1_ULUUUULLULLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨62500000,93750000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULLULLLLU row1_ULUUUULLULLLLL

end HeunSpectralTrees.Finite.High.Generated
