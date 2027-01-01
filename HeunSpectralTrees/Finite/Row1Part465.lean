module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULUU : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0e02c6063014c606381638839c60a0d6308630b9c42634bde43de5c6e32102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c61703180a0c606b426b1431858c2102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULU : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUULULUU row1_ULUULULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULLU : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d684d686b18422d70870b1842630b18431858e2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c604c63022c606b4263435c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row1_ULUULULLUULULLU row1_ULUULULLUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULLUULUL : Verified 1 ⟨⟨947916666,984374999⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULLUULULU row1_ULUULULLUULULL

end HeunSpectralTrees.Finite.High.Generated
