module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6c634c63631a2e07036303181a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c634f7a2c63631a631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row0_ULUUUULUUUULLUUUUUU row0_ULUUUULUUUULLUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUUL : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c634f7a2c63631a631b18d10c63631a631b18d1631b818c0d318d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUU : Verified 0 ⟨⟨1143750000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLUUUUU row0_ULUUUULUUUULLUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUULU : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f7a63110f631a63d1631b18d3d8e884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUULL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18f4c622f7a63d10f631a63d1631b18d3d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUUL : Verified 0 ⟨⟨1125000000,1143750000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUUUULLUUULU row0_ULUUUULUUUULLUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUUUULLUUU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUUUULLUUUU row0_ULUUUULUUUULLUUUL

end HeunSpectralTrees.Finite.High.Generated
