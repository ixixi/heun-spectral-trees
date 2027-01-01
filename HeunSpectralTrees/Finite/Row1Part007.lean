module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c4e20e27102c607016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c634c631a2c631a6318d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,62500000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ec607034c763031a2c636b43181a631b1a18c0d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULLUULU row1_UULUULULLUULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULLUUU row1_UULUULULLUUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLULU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18ec70c563630b184f63a63b158d02)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLULLU : Verified 1 ⟨⟨1130208333,1166666667⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c56d786381630380b4c63630b9c426318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLULLL : Verified 1 ⟨⟨1093750000,1130208333⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c0c6c606301630b4c63630b18426318532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLULL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULULLULLU row1_UULUULULLULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLUL : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULLULU row1_UULUULULLULL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULLUU row1_UULUULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c74f631a0e263713182e716b7138b1582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLLLU : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c6363194c797031b818ca0c62631163181318e886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,625000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c687034c6342638132c636b43185a635a1318c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 1 row1_UULUULULLLLU row1_UULUULULLLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULLL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULUULULLLU row1_UULUULULLLL

set_option maxHeartbeats 20000000 in
theorem row1_UULUULULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨500000000,750000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 0 row1_UULUULULLU row1_UULUULULLL

end HeunSpectralTrees.Finite.High.Generated
