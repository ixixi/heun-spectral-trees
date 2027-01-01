module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row1_UULULUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ac50c617630b18630318014e617308632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ec72d6863630b843194f6396b431b5a18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULULUU : Verified 1 ⟨⟨1093750000,1166666667⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e37084c631b18c22c6b42631d38e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULULUL : Verified 1 ⟨⟨1020833333,1093750000⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18f784c631b18c22c6b42631d318e816)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 0 row1_UULULULULUU row1_UULULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULULULULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨0,250000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x18c6b434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,125000000⟩⟩ := by
  exact Verified.join 2 row1_UULULULULU row1_UULULULULL

set_option maxHeartbeats 20000000 in
theorem row1_UULULULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨750000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULULULUU row1_UULULULUL

set_option maxHeartbeats 20000000 in
theorem row1_UULULULLUU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨125000000,250000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2d684c630263032c616303180a63185318590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULLUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,125000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c6c636b584c63426318132c636b43185a635a131ad0990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULLU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨250000000,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 3 row1_UULULULLUU row1_UULULULLUL

set_option maxHeartbeats 20000000 in
theorem row1_UULULULLL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨0,250000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1d7084c6063016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row1_UULULULL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,750000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row1_UULULULLU row1_UULULULLL

set_option maxHeartbeats 20000000 in
theorem row1_UULULUL : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 1 row1_UULULULU row1_UULULULL

set_option maxHeartbeats 20000000 in
theorem row1_UULULU : Verified 1 ⟨⟨1020833333,1166666667⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row1_UULULUU row1_UULULUL

end HeunSpectralTrees.Finite.High.Generated
