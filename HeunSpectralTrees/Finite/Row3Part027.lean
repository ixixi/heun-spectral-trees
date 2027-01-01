module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c4c2c60610d6863016b031084c62616313086b430b18d8426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUULU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18d6c630c6163082e716308630b18416d46b016b03580b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUULL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1cc2c620e27102e6163487138816d6073416b03580b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUUL : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULUUULULUULUULU row3_UULUUULULUULUULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUU : Verified 3 ⟨⟨1056818181,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULUULUUU row3_UULUUULULUULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULULU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨156250000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac54c617030a0e27162b818506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULULLU : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684c7022d6308634162b184358a0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULULLL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c0c684c7022d628634162b18431c40a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULULL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,156250000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row3_UULUUULULUULULLU row3_UULUUULULUULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULUL : Verified 3 ⟨⟨1022727272,1056818181⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULUUULULUULULU row3_UULUUULULUULULL

set_option maxHeartbeats 20000000 in
theorem row3_UULUUULULUULU : Verified 3 ⟨⟨1022727272,1090909091⟩,⟨125000000,187500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULUUULULUULUU row3_UULUUULULUULUL

end HeunSpectralTrees.Finite.High.Generated
