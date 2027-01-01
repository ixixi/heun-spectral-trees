module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUULU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c4e2c7a63110c71a631163031a13d8c6884c61631b087138b1898c6422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610f61631318c84c6862b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULUUL : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUULUULU row0_ULUUULLUUULUULL

end HeunSpectralTrees.Finite.High.Generated
