module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLLUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c74e2632c63a713190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLLUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c606b414c6163180a6c6163035e0a630b818c0530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULLLUU row1_UULUULUULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec72c636303194f63963031b1818ca0c6302631d1631d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULLLU row1_UULUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac614e26c61630a63130c630a62b185063832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6d6863034c6862b6b1843185a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac610c7863814c68630163b1c31d8e0a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULUUULUU row1_UULUULULUUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨687500000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e7110d63086c62631163181318e886b4b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨625000000,687500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e710c563086c627363139963185389b1c09c4c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULUUULLUU row1_UULUULULUUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2d6c616b0e6373197131b898c84c6163086b4371388b89c4431858c21a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULULUUULLU row1_UULUULULUUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULUUULU row1_UULUULULUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULUUUU row1_UULUULULUUUL

end HeunSpectralTrees.Finite.High.Generated
