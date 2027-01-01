module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLUUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c61630a0c7a7b18d02d630a630b1850635358c2816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLUUL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c620c6263102c62631071318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULULUULLUUU row1_ULUUULULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce20e7102e71073816c626310713188163131883898c40b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULULUULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUULULUULLUU row1_ULUUULULUULLUL

end HeunSpectralTrees.Finite.High.Generated
