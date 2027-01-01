module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUUUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1ed0c632e368631194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUUUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c626c6b0c62606313032c6268631343631343189a194)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUULULUUUU row2_UULUUULUUUULULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ce26c630e60713032e60631303713031898194f6063197b0318ca0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨140625000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULULUUU row2_UULUUULUUUULULUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULULU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1a8e602f607b014e3607b01631b4318da0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULULLU : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c626c6b0c62631363582c6a6b1536b189863131a9b58c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULULLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18e26e30d7137182d631363186b189b18c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULULL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULUUUULULULLU row2_UULUUULUUUULULULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,140625000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULUUUULULULU row2_UULUUULUUUULULULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULUUUULULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨125000000,156250000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULUUUULULUU row2_UULUUULUUUULULUL

end HeunSpectralTrees.Finite.High.Generated
