module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLLU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c4e22e263110c70263116313818c0884e616313888631388b1c098c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c4c2c7110c6263117318884c617138871388b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUULLLL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,187500000⟩,⟨500000000,625000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUULLLLU row0_ULUUULLUUULLLLL

end HeunSpectralTrees.Finite.High.Generated
