module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULULUU : Verified 1 ⟨⟨1039062499,1057291666⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18ac610c6173884c56308630b98426c686b142634358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULULUL : Verified 1 ⟨⟨1020833333,1039062499⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d0d6284c686b1426e063426318132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULULU : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULULULUU row1_ULUUUULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18ae0614c606b142638110c7027117035a131c0886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULULUL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULULULU row1_ULUUUULUULULULL

end HeunSpectralTrees.Finite.High.Generated
