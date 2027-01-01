module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c763184c70263132c6063037038196b1b1858ac31a18c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac56c61630b0c61630b630b18584c6362b158630b15b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c630c6b62b1584f6318631b5ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULULLUULU row0_ULUUULULULLUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULULLUUU row0_ULUUULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c636394c636397031b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLULL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0c72d71863c14f63186bc1631b5ac31d8c60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,625000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULULLULU row0_ULUUULULULLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULULLUU row0_ULUUULULULLUL

end HeunSpectralTrees.Finite.High.Generated
