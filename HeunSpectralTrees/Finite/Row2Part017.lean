module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUUUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c616c61630b4c61630b630b185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUUUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c42c6063016c6063017303180b4f787b81631b8c38de0a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULULUUUUU row2_UULUUULUULULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c616d68630b434e6873017b83dc0a2e1630b70b185a630b185b1858c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULUUUU row2_UULUUULUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUULUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c616c61630b4c606216303180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUULUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ce0e602e37187b814c6063017383180a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUULULUULUU row2_UULUUULUULULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c602e6063014c606216303180a2c606301630b185a6230b1818c0510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULUULU row2_UULUUULUULULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULULUUU row2_UULUUULUULULUUL

end HeunSpectralTrees.Finite.High.Generated
