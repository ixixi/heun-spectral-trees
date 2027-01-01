module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae10c6c617630b184c61630863630b18431a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c6c62632c62636313190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUULU : Verified 1 ⟨⟨838541666,875000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0e17084f638631b18c22c6302630318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUULL : Verified 1 ⟨⟨802083333,838541666⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c782c6863b18c14c6270318116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULLUULUULUULU row1_UULLUULUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULUULUUU row1_UULLUULUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c634c630263132c6363031a703181318990c627031963131898c86)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULU : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULLUULUULUU row1_UULLUULUULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULLU : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e14d630a0c6a70b6385318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULLL : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ee1634c6370b5a0c630a63185370b18c05358c2982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUULL : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULUULLU row1_UULLUULUULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULLUULUULU row1_UULLUULUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULLUULUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLUULUUU row1_UULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
