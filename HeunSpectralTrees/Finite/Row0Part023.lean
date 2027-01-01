module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLLUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨687500000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2c6363194f79631b18ca0c616310a630b18506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,687500000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e363194c61630a6c61631b18ca630b18530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULLUUULLLUU row0_UUULUULLUUULLLUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c614c6a6d630a638530d630a70b185063185318c2832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULLUUULLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row0_UUULUULLUUULLLU row0_UUULUULLUUULLLL

end HeunSpectralTrees.Finite.High.Generated
