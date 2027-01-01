module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLULUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc626c620c626311639b18882e70b6310639b188b185ce2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLULUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce22c6263110c62631171b8c84e26311631318886313188b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUUUULLULUU row0_ULUUULLUUUULLULUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c610c6163084c616308630b1ac22e60635b1ac173031ad8d60a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUUUULLUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUULLUUUULLULU row0_ULUUULLUUUULLULL

end HeunSpectralTrees.Finite.High.Generated
