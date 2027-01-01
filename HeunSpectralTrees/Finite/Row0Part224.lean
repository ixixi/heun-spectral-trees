module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c6063014c6063016303180a0c63630b185a631b1cb18d8c6502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c719638ca0c6363185a70b185b1818c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULULUULLUUUU row0_ULUUULULUULLUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c61630a0c63631a631b18d02c616308630b1842631b18d318d8c6816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULLUUU row0_ULUUULULUULLUUL

end HeunSpectralTrees.Finite.High.Generated
