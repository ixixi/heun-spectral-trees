module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6063014c616303180a6c6063016b18c318c60a6343180b58c218c630530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6d630b0d630b630b18584c636b586b185b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c6c630c6363584f6318631b18c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULULULLLULU row0_ULUUULULULLLULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULULLLUU row0_ULUUULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLLU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨312500000,375000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c61630b4c61630b7030b8185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,312500000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0f2d7863194d7186319631b18c381c0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,625000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULULLLLU row0_ULUUULULULLLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULULLL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULULLLU row0_ULUUULULULLLL

end HeunSpectralTrees.Finite.High.Generated
