module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c606c616b034e36308631b18422c6b631a6b4318c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c634c63631a2e37a630318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUUULUUUU row2_UULUULLUUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨375000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ad0c61684d686b422c616385a6b435a110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,375000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c0c604c63631a2c606302630318110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUUULUULU row2_UULUULLUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLUUUULUUU row2_UULUULLUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4e371a2c6310d606a26385b1c2d163138dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c6071a2e63110d606b026b43188d1631318dc6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 2 row2_UULUULLUUUULULU row2_UULUULLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUUUULUU row2_UULUULLUUUULUL

end HeunSpectralTrees.Finite.High.Generated
