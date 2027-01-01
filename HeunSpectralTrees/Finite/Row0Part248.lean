module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨937500000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c620c6263116a358106e716313188b6313188b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUUUL : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨875000000,937500000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c620e631163131106e716313188b738b1898c4582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUUU : Verified 0 ⟨⟨1181250000,1200000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUUUULUUUUUU row0_ULUUULLUUUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUULU : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18e6c732f7a73990c736399738b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUULL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2e716e71631388b0c6171388b738b1898c4584)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUUL : Verified 0 ⟨⟨1162500000,1181250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUULLUUUULUUUULU row0_ULUUULLUUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULUUUUU row0_ULUUULLUUUULUUUUL

end HeunSpectralTrees.Finite.High.Generated
