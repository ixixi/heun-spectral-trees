module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1e20e02c62a630ba18e5063b18c6814)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18afa7110c742711631c315cc2131d8ac6884)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨187500000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULULULUUUU row2_UULULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨156250000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2d6284c686b1842630b81c0530c57030a78398c413818c70886)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULULU : Verified 2 ⟨⟨949218750,984375000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae20c7102c6263d0631b1ac14d6310631358c68263883898f4116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULULL : Verified 2 ⟨⟨914062500,949218750⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18d0d6b084e06342638116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULULULUULULU row2_UULULULUULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULU : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,187500000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULULULUULUU row2_UULULULUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUULL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,187500000⟩,⟨500000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c4e26d70380a6ba1e530c7631a10638a832)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUUL : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,187500000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULULULUULU row2_UULULULUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUU : Verified 2 ⟨⟨914062500,984375000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULULULUUU row2_UULULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULULULUL : Verified 2 ⟨⟨843750000,914062500⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x1ac7790d636396381318c29b89c4c84c5636b8984318a1a2)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULULULU : Verified 2 ⟨⟨843750000,984375000⟩,⟨125000000,250000000⟩,⟨500000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULULULUU row2_UULULULUL

end HeunSpectralTrees.Finite.High.Generated
