module

public import HeunSpectralTrees.Spatial.Proofs.Tight

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUUUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨187500000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1c54e2717130b0c5731b886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUUUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1f4c632c6363431a1a63813c0990c6379631ba18c2d358ac6886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULULULUUUU row4_UULULULUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 7) (bits := 0x1ac62a0c7b086e3863b2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULULULUUU row4_UULULULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULUL : Verified 4 ⟨⟨796875000,863281250⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1aae862b63b94)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULU : Verified 4 ⟨⟨796875000,929687500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULULULUU row4_UULULULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUUUU : Verified 4 ⟨⟨896484375,929687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1d0d7084e0631970b1c426c718630b9c42631843185c4e22132)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUUUL : Verified 4 ⟨⟨863281250,896484375⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1d4f0a6f1a71532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨62500000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULULULLUUUU row4_UULULULLUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨62500000,125000000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1af2c635a7138990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUU : Verified 4 ⟨⟨863281250,929687500⟩,⟨62500000,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULULULLUUU row4_UULULULLUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLUL : Verified 4 ⟨⟨863281250,929687500⟩,⟨0,62500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 8) (bits := 0x1c0f8502c70638131c058e02814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLU : Verified 4 ⟨⟨863281250,929687500⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULULULLUU row4_UULULULLUL

set_option maxHeartbeats 20000000 in
theorem row4_UULULULLL : Verified 4 ⟨⟨796875000,863281250⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Speed.tightPacked (fuel := 6) (bits := 0x1e14d6bde422)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULULULL : Verified 4 ⟨⟨796875000,929687500⟩,⟨0,125000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row4_UULULULLU row4_UULULULLL

set_option maxHeartbeats 20000000 in
theorem row4_UULULUL : Verified 4 ⟨⟨796875000,929687500⟩,⟨0,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULULULU row4_UULULULL

end HeunSpectralTrees.Finite.High.Generated
