module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUUU : Verified 3 ⟨⟨1073863636,1090909091⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18d4d46b026d6a6a35132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUULU : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6d0c63684e3796b0871b8cb9a426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUULL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c2d0c61684e37197348631b18cb8de426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUUL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULLUUUUUUULU row3_UULUUULLUUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUUUUUUU row3_UULUUULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUULU : Verified 3 ⟨⟨1073863636,1090909091⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c4c616a26e16a6a35132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUULL : Verified 3 ⟨⟨1056818181,1073863636⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2d0c61684e7163087038cb18426c6168630b42738b1843de58c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULLUUUUUULU row3_UULUUULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULLUUUUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULLUUUUUUU row3_UULUUULLUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
