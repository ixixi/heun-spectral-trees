module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c0f11604d686319631318c4c86b831c0cb18d8c606422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x188c44c6163808630b18c0422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUULLLUUU row0_ULUUULLUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c617082e607138b98c4416c4630b18416313031898c458c4c6220b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULLLU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULLLUU row0_ULUUULLUULLLUL

end HeunSpectralTrees.Finite.High.Generated
