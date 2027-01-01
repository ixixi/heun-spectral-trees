module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c632c6363194c6063196b83de0a0c61630a630b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c72c6063014c61630a6c60630163031a0a630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLUUULLUUU row0_UUULUULLUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c614d630a6c61630a6b18530c61630a630b1c0506b185358c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUUULLUU row0_UUULUULLUUULLUL

end HeunSpectralTrees.Finite.High.Generated
