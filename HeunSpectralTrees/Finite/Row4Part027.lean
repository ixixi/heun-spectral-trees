module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨109375000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42c46214d46216a350a6c6163138b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,109375000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4d0c46222c56071b026a38d8116c616313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUUUUUUU row4_UULUUULLUUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨109375000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x188c42c46214c46216a310a6d6a630b1530)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,109375000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c2c614d46a16a350a6c716313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUUUUULU row4_UULUUULLUUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUUUUUU row4_UULUUULLUUUUUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨875000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1ac0c6263116c62630b18532c6b6318590)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨750000000,875000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x18c4c61630a6e16a630b18532c630b63318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUUUULU row4_UULUUULLUUUUULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨93750000,125000000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLUUUUUU row4_UULUUULLUUUUUL

end HeunSpectralTrees.Finite.High.Generated
