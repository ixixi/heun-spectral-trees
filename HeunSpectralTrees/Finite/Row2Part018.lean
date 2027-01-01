module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42c463016c4621623580b4e3631971b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6d0e3702e36871bc14c719638ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULULULUUU row2_UULUUULUULULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18e2e10c71684d606310b6b031885a2c61630a635b1ad10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULULUU row2_UULUUULUULULULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULLUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4f0e2702c4621623180b4c636b01631b18ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULLUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,140625000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c6c0e3702e36071b814c719638ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULLU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨625000000,750000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUULULULLUU row2_UULUUULUULULULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULLL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,625000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d2e10c717084c61630b6b03185a2c61630a6b85b1c2d10)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUULULULLU row2_UULUUULUULULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUULULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULUULULULU row2_UULUUULUULULULL

end HeunSpectralTrees.Finite.High.Generated
