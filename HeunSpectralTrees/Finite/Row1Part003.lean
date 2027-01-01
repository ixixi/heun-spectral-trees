module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e04c626c630263132c63026313703181318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUULUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac6e1630c636319631b818c84d708630b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUULUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c763963b18c84d68630b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUULU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULLUULUU row1_UULUULUULLUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUULL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c63963b1c84c606b8426c636b1863b1cb1d8c6426b431858c2132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULUULLUULU row1_UULUULUULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULLUUU row1_UULUULUULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6e0634c637031a2c6363031a631b1818d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac610c606c61738886b8434c61630863436388b89c44358c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0c606c6163086b434d7086303630b18435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULUULLULLU row1_UULUULUULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULLULU row1_UULUULUULLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULLUU row1_UULUULUULLUL

end HeunSpectralTrees.Finite.High.Generated
