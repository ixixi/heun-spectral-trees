module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42d46a14e36071b01631b4318da0a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUULU : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4d6a6c62b0c62635363582c616313188b6b1858635358c29b58c2c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUULL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6e30c737182c630b7186b189b8c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUUUUUUUULU row2_UULUUULLUUUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUUUUUUUU row2_UULUUULLUUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c48c46222e3635a471b031ada116)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULLUU : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨937500000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2d6863416d630b0c616303180b6b18582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULLUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨875000000,937500000⟩,⟨875000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c47116c630b0c617138b6318582)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULLU : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨875000000,1000000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLUUUUUUULLUU row2_UULUUULLUUUUUUULLUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,875000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18d6d0c6b7182c630b71863185b8c14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUULL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUUUUUUULLU row2_UULUUULLUUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUUUUUULU row2_UULUUULLUUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUUUUUUUU row2_UULUUULLUUUUUUUL

end HeunSpectralTrees.Finite.High.Generated
