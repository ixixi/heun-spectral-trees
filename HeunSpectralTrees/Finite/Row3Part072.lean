module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUUUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x18c54d62a7130b0c57131b886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUUUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c634d632d6b62b9c42638131c0990fa79631b1a18d0d3dc0d6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULULULUUUU row3_UULULULUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac630a0d63b086e3a63b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULULULUUU row3_UULULULUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULUL : Verified 3 ⟨⟨818181818,886363636⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1aae862b63b194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULU : Verified 3 ⟨⟨818181818,954545454⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULULULUU row3_UULULULUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUUUU : Verified 3 ⟨⟨920454545,954545454⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x18e10d7084e07017031c0a6d630870b1c426b1843185c4e22132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUUUL : Verified 3 ⟨⟨886363636,920454545⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1d4c630a6e31a718532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULULULLUUUU row3_UULULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1af2c635a713a990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUU : Verified 3 ⟨⟨886363636,954545454⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row3_UULULULLUUU row3_UULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLUL : Verified 3 ⟨⟨886363636,954545454⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0f8502c60638131c058e02814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLU : Verified 3 ⟨⟨886363636,954545454⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULULULLUU row3_UULULULLUL

set_option maxHeartbeats 20000000 in
theorem row3_UULULULLL : Verified 3 ⟨⟨818181818,886363636⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x18f014d6bde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row3_UULULULL : Verified 3 ⟨⟨818181818,954545454⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row3_UULULULLU row3_UULULULLL

set_option maxHeartbeats 20000000 in
theorem row3_UULULUL : Verified 3 ⟨⟨818181818,954545454⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row3_UULULULU row3_UULULULL

end HeunSpectralTrees.Finite.High.Generated
