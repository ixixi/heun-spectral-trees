module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18af02610e26361631813189b1c84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ae0614e2563130a0d62a62b89506)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c604e71063814e263122c5630a631318839c0a6313818a910)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0c684c622e6163138862b8814c617030a63811631388b1e9c4431858c28a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUUULLUULU row2_UULUUUULLUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUUULLUUU row2_UULUUUULLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c54e22c617030a6318510ea7162b8185318a886e86b142713a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUUULLUU row2_UULUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLLU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18ae250c62616318138884d628712b1898426c7863b1d8422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLLL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c50c5631b484c7422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULLL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUUULLLU row2_UULUUUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUULL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUUULLU row2_UULUUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUUULU row2_UULUUUULL

end HeunSpectralTrees.Finite.High.Generated
