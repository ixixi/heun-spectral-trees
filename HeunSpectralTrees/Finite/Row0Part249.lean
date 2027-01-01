module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUULU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0c61706d6308630b18432d60630b836b8431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac616d630b0d630b6b18584d630b6b18586b431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULUUULU row0_ULUUULLUUUULUUULL

end HeunSpectralTrees.Finite.High.Generated
