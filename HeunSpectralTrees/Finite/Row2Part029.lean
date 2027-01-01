module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c42c46214d46a16b03d80a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6d0c63702c6378635bc14d71363186b89b18c1713189b1ac3898c4d8c60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUUUUULUU row2_UULUUULLUUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULLU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18c2c614c46216a350a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULLL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c0e3602e360631b414d63137186b89b8c1630b1a9b1ac3898c4d8d60a6)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUUUUULLU row2_UULUUULLUUUUUULLL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUUUUUULU row2_UULUUULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUULUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x1c2e263116c62630b18532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUULUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614c462162350a6c61630a7303d80bd81c6c0532)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUULU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUUUUULUU row2_UULUUULLUUUUULUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUULL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2e14c62162310a6d68630a623980b51ec0532c626b5363131858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row2_UULUUULLUUUUULU row2_UULUUULLUUUUULL

end HeunSpectralTrees.Finite.High.Generated
