module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLLU : Verified 2 ⟨⟨843750000,914062500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1e10e82c6a631388871358c2814e28738b1c098c442743185ac614116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLLL : Verified 2 ⟨⟨843750000,914062500⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18e10c70170389d4084e171b8c8631b1c0cba1ac610d8c4c7026422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULLLL : Verified 2 ⟨⟨843750000,914062500⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 1 row2_UULULLLLU row2_UULULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c4ac6b9427110d781286e382)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUULU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ae8614e861631b18de43818ca0d762b1d8502)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUULLU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c614c616c616343a0a6b818530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUULLL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c7863194c7863196b5b1858c2c318a1d0ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUULL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UULLUUULLU row2_UULLUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUUULU row2_UULLUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULLUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULLUUUU row2_UULLUUUL

end HeunSpectralTrees.Finite.High.Generated
