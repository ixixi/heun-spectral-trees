module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULUU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c702c616c70170b4e63063358817031a0b703180b185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec4c77a2c762631b1d10e6306331816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ec630f63184c637318631b98c22c7863027b18c3d8e116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 2 row3_UUULLUUULULULUU row3_UUULLUUULULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c0c604e787b1c22e630631318816c627b116313d888638398c0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULUL : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row3_UUULLUUULULULU row3_UUULLUUULULULL

set_option maxHeartbeats 20000000 in
theorem row3_UUULLUUULULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row3_UUULLUUULULUU row3_UUULLUUULULUL

end HeunSpectralTrees.Finite.High.Generated
