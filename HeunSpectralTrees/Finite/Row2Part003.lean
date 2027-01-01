module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULUU : Verified 2 ⟨⟨843750000,984375000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d4c622c61630ba6353190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULULUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨875000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ac6e16b0e2711630b7131c08b1c4584d708630b1c4426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULULUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨750000000,875000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2c6a0c686c7639631d3898c86b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLULULUU row2_UUULLULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULULL : Verified 2 ⟨⟨843750000,914062500⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c0e1631c84c7426c63870b1b185ac27031a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULUL : Verified 2 ⟨⟨843750000,984375000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLULULU row2_UUULLULULL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULU : Verified 2 ⟨⟨843750000,984375000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLULUU row2_UUULLULUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULLUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c707014c61630b1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULLUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6d6b0d630863432c76397135b898c87388b898c44358c2194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULLU : Verified 2 ⟨⟨914062500,984375000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row2_UUULLULLUU row2_UUULLULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULLL : Verified 2 ⟨⟨843750000,914062500⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1d0c617bc84c636b184381a2c7426318516)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UUULLULL : Verified 2 ⟨⟨843750000,984375000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row2_UUULLULLU row2_UUULLULLL

set_option maxHeartbeats 20000000 in
theorem row2_UUULLUL : Verified 2 ⟨⟨843750000,984375000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row2_UUULLULU row2_UUULLULL

end HeunSpectralTrees.Finite.High.Generated
