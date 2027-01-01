module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULUU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c6c62632c62a736313190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d0d684c636b422d68630b1842631b158c2110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULULLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac6d6b0c616b63b1c84d686303630b18435a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULULLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6d630d6b630b584c686303630b1b185ac22)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,62500000⟩⟩ := by
  exact Verified.join 0 row1_UULUULULULULLU row1_UULUULULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULULULU row1_UULUULULULULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULULUU row1_UULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ac6c61634c6163630b15a0c630a71362b185318982)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLLUU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨562500000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e2f790c7639631b18c84c616303180a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLLUL : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨500000000,562500000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f0c782e07016c63631863b18c163431a0b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLLU : Verified 1 ⟨⟨1057291666,1093750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULULLLUU row1_UULUULULULLLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLLL : Verified 1 ⟨⟨1020833333,1057291666⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c610c616f7963b1c8630380b4c6163087bcb1d8e426b4358a132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULULULLLU row1_UULUULULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULULL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,625000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULULLU row1_UULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,750000000⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULULU row1_UULUULULULL

end HeunSpectralTrees.Finite.High.Generated
