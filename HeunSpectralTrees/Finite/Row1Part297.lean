module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUULUU : Verified 1 ⟨⟨1125651041,1130208333⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d6a0d6a6b18506d6a630b1850630b1853185ef2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUULUL : Verified 1 ⟨⟨1121093749,1125651041⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1ce20c6263506c62635063535a834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUULU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUUUUUUULUU row1_ULUUUULLUUUUULUUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUULL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c0d686c686b8834d707131883731883189ad41a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨117187500,121093750⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUUUUULU row1_ULUUUULLUUUUULUUUUUUULL

end HeunSpectralTrees.Finite.High.Generated
