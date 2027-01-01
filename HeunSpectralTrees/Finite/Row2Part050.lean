module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622c6263110c5630a631318882c626311631318886313188b1898c4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULUUL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4e22c6263110d6a6b18502c62631163131888631388b1898c4414)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLUUULUUU row2_UULUULLUUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2e710c6263502c717388738b9c414e7173886b539c41638b1c439c5ce20a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUULUU row2_UULUULLUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610c626311631318886c617086313188b98c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2c0c63117086c478b8434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUUULLUU row2_UULUULLUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLLU : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c622c6263110c606311631cc84c626311631318886313188b1898c4422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2e10e17084c616308630b18422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULLL : Verified 2 ⟨⟨1054687500,1089843750⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UULUULLUUULLLU row2_UULUULLUUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UULUULLUUULLU row2_UULUULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUULLUUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULUULLUUULU row2_UULUULLUUULL

end HeunSpectralTrees.Finite.High.Generated
