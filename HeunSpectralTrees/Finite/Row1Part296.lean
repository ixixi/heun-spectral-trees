module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUUUU : Verified 1 ⟨⟨1125651041,1130208333⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4d6a0d6a6b18506d6a630b1850630b1853185ef2834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUUUL : Verified 1 ⟨⟨1121093749,1125651041⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1c0e04c6063026c62635063535a834)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨937500000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULLUUUUULUUUUUUUUUU row1_ULUUUULLUUUUULUUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUUL : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,937500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c626d687318834d71071318837131883189ad41a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULLUUUUULUUUUUUUU : Verified 1 ⟨⟨1121093749,1130208333⟩,⟨121093750,125000000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULUUUULLUUUUULUUUUUUUUU row1_ULUUUULLUUUUULUUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
