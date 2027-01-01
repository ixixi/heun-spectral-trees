module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c61634c63631a2c5636303185a631b1818d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c7034c6370381a2e07036303181a70381b1818c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULULUUULLUUU row0_ULUUULULUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6f2c6363194c636319631b18ca0c7631a7b18d1631b18d31d8c6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨375000000,437500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUUULLUU row0_ULUUULULUUULLUL

end HeunSpectralTrees.Finite.High.Generated
