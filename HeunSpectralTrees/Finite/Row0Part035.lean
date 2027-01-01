module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨93750000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c614c630a0c630a6318d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUUUL : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,93750000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c6c70c606319630318c84c6370b843181a631b5a18c2d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUUU : Verified 0 ⟨⟨1012500000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 3 row0_UUULULLUULUUUUU row0_UUULULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUULU : Verified 0 ⟨⟨993750000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18c2c6063194c630a6c6370b843181a6318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUULL : Verified 0 ⟨⟨975000000,993750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c2c6c606301630b4c6370b843181a635a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUUL : Verified 0 ⟨⟨975000000,1012500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUUULU row0_UUULULLUULUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULULLUULUUU : Verified 0 ⟨⟨975000000,1050000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULULLUULUUUU row0_UUULULLUULUUUL

end HeunSpectralTrees.Finite.High.Generated
