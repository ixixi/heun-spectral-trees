module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ec632c7630b1863b185c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ac616c63718d1631a1318c688630b18c28318d8c6340b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLLUUU row2_UUULLLUUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18f2c6396c631a630b597b1858ad38c29d4c8630b58c2831d8c2c60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLLUU row2_UUULLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLLL : Verified 2 ⟨⟨843750000,984375000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e17b1c84c6b18426e36b5b1e58c2c2630b89c4432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLL : Verified 2 ⟨⟨843750000,1125000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLLU row2_UUULLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨375000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c0c563a84)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨312500000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ce20e02c70616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUULU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c60614c6061738380a0e26318902)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUULL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c707014c7122c62717138831c0a713818510)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUUL : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,312500000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUUUULUULU row2_UULUUUUULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUU : Verified 2 ⟨⟨1054687500,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUUUULUUU row2_UULUUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULUL : Verified 2 ⟨⟨984375000,1054687500⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4d630a0c7102e2631507816c7107032)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUUUULUU row2_UULUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUULL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c0d6a84c2c6286388380a7031c0185378110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUUL : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,375000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUUUULU row2_UULUUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUUUU : Verified 2 ⟨⟨984375000,1125000000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUUUUU row2_UULUUUUUL

end HeunSpectralTrees.Finite.High.Generated
