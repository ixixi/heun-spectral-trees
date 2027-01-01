module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLUU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0c2c607014c607016343180a6c60630163431a0a6b43158c2131a1af08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLULU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684c616308630b18426c686b426b18431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLULL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c604c6063022d686b1842634358a116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLLUUULLULU row1_ULUUULLLUUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row1_ULUUULLLUUULLUU row1_ULUUULLLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLLU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c2c6863014c6863016b435a0a0c61630a7030b181c0502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e0614e0616303180a0c5630a630b818502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUULLLUUULLLU row1_ULUUULLLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLLUUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULLLUUULLU row1_ULUUULLLUUULLL

end HeunSpectralTrees.Finite.High.Generated
