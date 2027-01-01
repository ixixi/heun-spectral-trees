module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c607194c6071963038ca0e1630b70b185a70b185b858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32e37194e371971b8ca0e1630b70b185a630b185b1858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULULUUU row0_ULUUULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨875000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c6e32c607194e371963038ca0d630b70b185a70b185b858c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,875000000⟩,⟨0,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f2c607194e371971b8ca0c6b6b185a6b185b58c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUULLUULULULU row0_ULUUULLUULULULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUULLUULULU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUULLUULULUU row0_ULUUULLUULULUL

end HeunSpectralTrees.Finite.High.Generated
