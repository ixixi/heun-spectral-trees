module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUULU : Verified 1 ⟨⟨1148437500,1166666667⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac0c617086d68630b18432d60630b8436b431858c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUULL : Verified 1 ⟨⟨1130208333,1148437500⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad0c6163086d68630b18434d68630b184370b8431858e21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUULLUUUULUUUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUULLUUUULUUULU row1_ULUUULLUUUULUUULL

end HeunSpectralTrees.Finite.High.Generated
