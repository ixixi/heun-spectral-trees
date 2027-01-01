module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ad6c630d6b63584c636318631b18c22d46a2631b18d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e30c63684c6378631bc22e371a71bd10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUUULULUU row3_UULUUULUUUULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULLU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ce2c610e7163084d636318631b18c22d46a26a318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULLL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c6e30c637184e616318631b8c22c6371a6a318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULUUUULULLU row3_UULUUULUUUULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULUUUULUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULUUUULULU row3_UULUUULUUUULULL

end HeunSpectralTrees.Finite.High.Generated
