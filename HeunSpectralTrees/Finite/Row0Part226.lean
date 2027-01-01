module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨281250000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c614c616380a6c61630a703180b1818c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,281250000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c616c61630b4c61630b630b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULULUULLLUUU row0_ULUUULULUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61630b4c61630b630b185a0c61630b630b1858630b185b1858c2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULULUULLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULULUULLLUU row0_ULUUULULUULLLUL

end HeunSpectralTrees.Finite.High.Generated
