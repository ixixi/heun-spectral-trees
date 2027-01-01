module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 9) (bits := 0x1ac614e27116c61631431a0a631a13c08b0ea6bd85062b18a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c6c6b1a0e0632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row1_ULLUULUUUU row1_ULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUUL : Verified 1 ⟨⟨729166666,802083333⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac2c63630b1587438194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUU : Verified 1 ⟨⟨729166666,875000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row1_ULLUULUUU row1_ULLUULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULUUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1ac614c61638c31e0a0c631a631b1858ad02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULUUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c684d631a2c6163c31e0a631b1a18c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULUU : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_ULLUULULUUU row1_ULLUULULUUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULUL : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18c2c630a0c71071c16)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULU : Verified 1 ⟨⟨802083333,875000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 2 row1_ULLUULULUU row1_ULLUULULUL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULULL : Verified 1 ⟨⟨729166666,802083333⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c2d6c61713e8863a8318c60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULUL : Verified 1 ⟨⟨729166666,875000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 0 row1_ULLUULULU row1_ULLUULULL

set_option maxHeartbeats 20000000 in
theorem row1_ULLUULU : Verified 1 ⟨⟨729166666,875000000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row1_ULLUULUU row1_ULLUULUL

end HeunSpectralTrees.Finite.High.Generated
