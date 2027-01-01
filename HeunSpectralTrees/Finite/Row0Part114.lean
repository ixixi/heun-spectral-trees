module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUULLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c6c634e371a2c63631a631b18d10c63631a631b18d16313188b1c098c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUULLLU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨937500000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622c70263116c62631163031813818c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUULLLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,937500000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2c62631163813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUULLL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUULLUUULLLU row0_ULUUUULUUULLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUULLUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUUULLUUULLU row0_ULUUUULUUULLUUULLL

end HeunSpectralTrees.Finite.High.Generated
