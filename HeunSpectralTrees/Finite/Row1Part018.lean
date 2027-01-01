module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULLLU : Verified 1 ⟨⟨583333333,729166666⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c743084c7502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUUU : Verified 1 ⟨⟨656249999,729166666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c4c6d710632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUULU : Verified 1 ⟨⟨656249999,729166666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c0c63084c63a63b1858d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUULL : Verified 1 ⟨⟨656249999,729166666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c72f703190c636b84318196381385ba98e1418e02c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUUL : Verified 1 ⟨⟨656249999,729166666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULLLLUUULU row1_UULLLLUUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUU : Verified 1 ⟨⟨656249999,729166666⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULLLLUUUU row1_UULLLLUUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUUL : Verified 1 ⟨⟨656249999,729166666⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ef90f639631b185ac84f02638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUU : Verified 1 ⟨⟨656249999,729166666⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULLLLUUU row1_UULLLLUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLUL : Verified 1 ⟨⟨656249999,729166666⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ee31b85a2d70b196)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLU : Verified 1 ⟨⟨656249999,729166666⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_UULLLLUU row1_UULLLLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULLLLL : Verified 1 ⟨⟨583333333,656249999⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 11) (bits := 0x1f2e16c7631c8630b638e8b1d8e063283858e221b1c0594)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULLLL : Verified 1 ⟨⟨583333333,729166666⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_UULLLLU row1_UULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULLL : Verified 1 ⟨⟨583333333,729166666⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_UULLLU row1_UULLLL

end HeunSpectralTrees.Finite.High.Generated
