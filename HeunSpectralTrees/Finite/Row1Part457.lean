module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULLU : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18af614f61631bca0c63631a7b18d16381b1818c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULLL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2f614f61631bca0c63631a7b18d1631b818c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULULL : Verified 1 ⟨⟨947916666,984374999⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULUULULLU row1_ULUULULUULULLL

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULLU : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4c2c6a6b150638114e06314262bd853d858c6f282638131a9ac54110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULLL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1c4f2c6a6b150631a114e06314263811635358a831a9ac541b1e18ec6308a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUULULUULL : Verified 1 ⟨⟨947916666,1020833333⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUULULUULLU row1_ULUULULUULLL

end HeunSpectralTrees.Finite.High.Generated
