module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row5_UULLUUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨250000000,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1d4d72c6163c318ca6b18531a990d6b1d85071a816f128703616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULUUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨125000000,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6284f422c6b1427116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULUUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c0e02c63110d60634b18816358084c571bc8630bc0985b898c4d8c606422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULUU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULLUULUUU row5_UULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULUL : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac7190c6071b18c2c14c70870b5e426318c21318f08b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULU : Verified 5 ⟨⟨966796875,1031250000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row5_UULLUULUU row5_UULLUULUL

set_option maxHeartbeats 20000000 in
theorem row5_UULLUULL : Verified 5 ⟨⟨902343750,966796875⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c7084e871b0b2d6b5a5062b5ac561162b15bc96)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLUUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULLUULU row5_UULLUULL

set_option maxHeartbeats 20000000 in
theorem row5_UULLUU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row5_UULLUUU row5_UULLUUL

set_option maxHeartbeats 20000000 in
theorem row5_UULLUL : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18f2e97cb89c64318daca0d71e50630b6b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULLU : Verified 5 ⟨⟨902343750,1031250000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row5_UULLUU row5_UULLUL

set_option maxHeartbeats 20000000 in
theorem row5_UULLL : Verified 5 ⟨⟨773437500,902343750⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ae1634b5a584e38862b632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_UULL : Verified 5 ⟨⟨773437500,1031250000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row5_UULLU row5_UULLL

set_option maxHeartbeats 20000000 in
theorem row5_UL : Verified 5 ⟨⟨515625000,773437500⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 11) (bits := 0x1c2f0872c617038c60b1ad61aca63bbe58ed7721315b90)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row5_L : Verified 5 ⟨⟨0,515625000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 4) (bits := 0x1e80)
  decide +kernel

end HeunSpectralTrees.Finite.High.Generated
