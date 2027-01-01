module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUULUU : Verified 1 ⟨⟨1075520833,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2c616c61730b0c61630b630b9c584e7162b185862b185b185cc2c22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUULUL : Verified 1 ⟨⟨1057291666,1075520833⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2e710e271630b18584c56308630b9c422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 0 row1_ULUUUULUULLLUULUU row1_ULUUUULUULLLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUULL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ae20c682c563086b8c14c626b50731881738b1858c2c3189ad40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULUUUULUULLLUUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  exact Verified.join 2 row1_ULUUUULUULLLUULU row1_ULUUUULUULLLUULL

end HeunSpectralTrees.Finite.High.Generated
