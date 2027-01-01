module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULLLU : Verified 2 ⟨⟨843750000,984375000⟩,⟨250000000,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1c2d6c6963185358c8714380b4f128616)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLLLUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1e20f7ad02d7185063c2831d40b2e874174314b6318c2135cb2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLLLUL : Verified 2 ⟨⟨843750000,914062500⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x1c0c6b2c6162b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLLLU : Verified 2 ⟨⟨843750000,984375000⟩,⟨0,250000000⟩,⟨250000000,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULLLLUU row2_UULLLLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULLLLL : Verified 2 ⟨⟨843750000,984375000⟩,⟨0,250000000⟩,⟨0,250000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 5) (bits := 0x1c2e1790)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULLLL : Verified 2 ⟨⟨843750000,984375000⟩,⟨0,250000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULLLLU row2_UULLLLL

set_option maxHeartbeats 20000000 in
theorem row2_UULLL : Verified 2 ⟨⟨843750000,984375000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULLLU row2_UULLLL

set_option maxHeartbeats 20000000 in
theorem row2_ULUUU : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 4) (bits := 0x1c0a)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULUULU : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨250000000,500000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c6284e82)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULUULLU : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x18e02d6c702631e117134b0c781630b6381318c708b89d0586b18432)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULUULLL : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,500000000⟩,⟨0,250000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ed630f63187032)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULUULL : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,250000000⟩⟩ := by
  exact Verified.join 2 row2_ULUULLU row2_ULUULLL

set_option maxHeartbeats 20000000 in
theorem row2_ULUUL : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,500000000⟩⟩ := by
  exact Verified.join 3 row2_ULUULU row2_ULUULL

set_option maxHeartbeats 20000000 in
theorem row2_ULUU : Verified 2 ⟨⟨703125000,843750000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 3 row2_ULUUU row2_ULUUL

set_option maxHeartbeats 20000000 in
theorem row2_ULULUU : Verified 2 ⟨⟨703125000,843750000⟩,⟨250000000,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1d0c632d56c6b1842631537b818d31590c62b187016)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULULULU : Verified 2 ⟨⟨703125000,843750000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c684e0616d63087bcb1ad8c6426318c2138e8b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULULULL : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e0f63582f0a63c650638c31ad8f2d696110)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULULUL : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row2_ULULULU row2_ULULULL

set_option maxHeartbeats 20000000 in
theorem row2_ULULU : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,500000000⟩,⟨500000000,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row2_ULULUU row2_ULULUL

set_option maxHeartbeats 20000000 in
theorem row2_ULULL : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,500000000⟩,⟨0,500000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c2e16390f70b18632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_ULUL : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,500000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 2 row2_ULULU row2_ULULL

set_option maxHeartbeats 20000000 in
theorem row2_ULU : Verified 2 ⟨⟨703125000,843750000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 1 row2_ULUU row2_ULUL

set_option maxHeartbeats 20000000 in
theorem row2_ULL : Verified 2 ⟨⟨562500000,703125000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 11) (bits := 0x18c72f43818ca0e26371858d07432c7631ca631cb85dc0c6e507030b632)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UL : Verified 2 ⟨⟨562500000,843750000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩ := by
  exact Verified.join 0 row2_ULU row2_ULL

end HeunSpectralTrees.Finite.High.Generated
