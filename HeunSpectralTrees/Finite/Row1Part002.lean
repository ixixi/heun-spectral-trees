module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c0c6d68634c606363431a2c60636b1843181a63031b58c21c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLUU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec72c76390e163086e2637131971389b189c4c871388b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLUL : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2e26390d63086c62631d1631d318e88738b89c4434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULUULLUU row1_UULUULUULUULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLLU : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨812500000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610d686c626319631398c8630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨750000000,812500000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c610d686e271163131888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULUULLLU row1_UULUULUULUULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULUULUULLU row1_UULUULUULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULUULU row1_UULUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c74e2632e273713190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2d6863b1c14c63026318116c616b8431d8e0a63181318c08b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULUULULUU row1_UULUULUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec72c606363038194c6363196343181b5a18c0ca0c63a631d16318d318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULUULUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULUULULU row1_UULUULUULULL

end HeunSpectralTrees.Finite.High.Generated
