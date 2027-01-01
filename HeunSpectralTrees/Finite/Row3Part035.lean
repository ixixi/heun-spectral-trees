module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUUU : Verified 3 ⟨⟨1073863636,1090909091⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c8d630a7106c6a6a31858132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUULU : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2d0c61684c68634171b88638c31e0b8dc6426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUULL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c614d6a0c71063416bac35c60a75b8cb18c4dc56506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUUL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLUUUULUULU row3_UULUUULLUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUUULUUU row3_UULUUULLUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULULU : Verified 3 ⟨⟨1073863636,1090909091⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c61630a6c62630b5132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULULL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac0d684e0701630870380b5a426d68630b42630b184381c05ad2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUUULULU row3_UULUUULLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLUUUULUU row3_UULUUULLUUUULUL

end HeunSpectralTrees.Finite.High.Generated
