module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨562500000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e04c7022c622630318110c60634270318116b0358131a1ad0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLULUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,156250000⟩,⟨562500000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c622c631116d71340)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨562500000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUULLULUU row0_ULUUULLUUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLULL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,562500000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4c63116c7340c62631163813188b6313188b1889c0c604582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUULLULU row0_ULUUULLUUULLULL

end HeunSpectralTrees.Finite.High.Generated
