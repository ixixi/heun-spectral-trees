module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18c4c620c66302)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae10c684c626e163086b4263132c606301630a630b13630b184318531858990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULUUUU row4_UUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUULU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c54c6162a0d6262b102)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUULL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c616c616b4e0701630b630b15a0d686b630b1a703180b185b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUUL : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row4_UUULLUULUULU row4_UUULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUU : Verified 4 ⟨⟨996093750,1062500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUULUUU row4_UUULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULULU : Verified 4 ⟨⟨929687500,996093750⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e04c6063022e716c6863026b4318116313188b0e61633886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULULL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae04c626e070263132c6863630b1a6343181318990c6263107318816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULUL : Verified 4 ⟨⟨929687500,996093750⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row4_UUULLUULULU row4_UUULLUULULL

set_option maxHeartbeats 20000000 in
theorem row4_UUULLUULU : Verified 4 ⟨⟨929687500,1062500000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row4_UUULLUULUU row4_UUULLUULUL

end HeunSpectralTrees.Finite.High.Generated
