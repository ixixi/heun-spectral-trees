module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d4c61630a6d6a630b18530c6a62b18536b18531858c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c6b4c6b63185a0c636318631b1ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUULLLUU row1_ULUUULULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634c63631a0e271371318982c63635a635b18c2d06313189b1898d4c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUULLLU row1_ULUUULULUULLLL

end HeunSpectralTrees.Finite.High.Generated
