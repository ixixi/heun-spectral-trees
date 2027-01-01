module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d684c630a6e2632c63630b5a7138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUULU : Verified 5 ⟨⟨999023437,1031250000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x188c42c463194d60630b630b185a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUULL : Verified 5 ⟨⟨966796875,999023437⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c632e790c6363197bc84d68630b630b43185a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULUUULUUUULU row5_UULUUULUUUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULUUUUU row5_UULUUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c604c622c63427116c606302631163035813188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUULL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae16c6b0d6b63584d686b436b4315a1a2e16870b02623581b858c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row5_UULUUULUUULU row5_UULUUULUUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUULUUUU row5_UULUUULUUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c2c63790d68630b6319638b843818c84c68631bd8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUULL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c6c2e0634363194c6379630b4381c0ca0f6b5a630b18de502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULUUULUULU row5_UULUUULUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULUUULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULUUULUUU row5_UULUUULUUL

end HeunSpectralTrees.Finite.High.Generated
