module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨375000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c76394c61631b18ca0d630a6bd8506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULLL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c56d61630b0c68630b631b196b18438185b18d8c6c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨250000000,500000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_ULUULLUULLU row1_ULUULLUULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c5630a0d62a62b18506c626315063131a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUUUL : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c4c6a0e263506e7106b8832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUUU : Verified 1 ⟨⟨984374999,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULLULUUUUUU row1_ULUULLULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ae20c706c607032c6263507131a837138835c4194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULLULUUUU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUULLULUUUUU row1_ULUULLULUUUUL

end HeunSpectralTrees.Finite.High.Generated
