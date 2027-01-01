module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110c62631163d318884e27163138886313188b1e98c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUULU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f631a63110f631a63d1631b18d3d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUULL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c622f7a63110f71a63d1631b18d3d8c6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUUL : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row0_ULUUUULUULULUUUULU row0_ULUUUULUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUU : Verified 0 ⟨⟨1106250000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULULUUUUU row0_ULUUUULUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUULU : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨171875000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e2710e6173886e27163138887138b189c434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUULL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,171875000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4e22c6263110e27163138886c62631163d318886313188b1e98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUUL : Verified 0 ⟨⟨1087500000,1106250000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row0_ULUUUULUULULUUULU row0_ULUUUULUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_ULUUUULUULULUUU : Verified 0 ⟨⟨1087500000,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row0_ULUUUULUULULUUUU row0_ULUUUULUULULUUUL

end HeunSpectralTrees.Finite.High.Generated
