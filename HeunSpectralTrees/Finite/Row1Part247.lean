module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLUUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e610e617b884c61738871b8b18d8c6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLUUL : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e710e7163138886e717138c863138cb1898c6434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUUULUULLLLLUUU row1_ULUUUULUULLLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ac610c6163086c616308630b89c434d62862b18426b1843185cc2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLLLUU row1_ULUUUULUULLLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d63084e063422c56308630b9c426b143158c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d684e063422d628630b1842634358c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULUULLLLLLU row1_ULUUUULUULLLLLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLLLLU row1_ULUUUULUULLLLLL

end HeunSpectralTrees.Finite.High.Generated
