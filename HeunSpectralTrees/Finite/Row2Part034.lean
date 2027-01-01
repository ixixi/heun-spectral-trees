module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUUUU : Verified 2 ⟨⟨1107421875,1125000000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 6) (bits := 0x18e22c46216c62162310b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUUUL : Verified 2 ⟨⟨1089843750,1107421875⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 7) (bits := 0x1c4c0c62682c62706353816e360631b81635b8835adc60b4)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨109375000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 0 row2_UULUUULLUULUUUUUU row2_UULUUULLUULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,109375000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1a8e602c62686313416e60713016353831adc40b4c616310b630b11885a0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULUUUUU row2_UULUUULLUULUUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1c2e14c6216310a6e16870b42623980b11cc0532c626b536b131858c2990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨93750000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row2_UULUUULLUULUUUU row2_UULUUULLUULUUUL

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUUL : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,93750000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 10) (bits := 0x1c6270b85371a3118c4c0cb8d1a8c6a6865328)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row2_UULUUULLUULUU : Verified 2 ⟨⟨1089843750,1125000000⟩,⟨62500000,125000000⟩,⟨625000000,750000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 1 row2_UULUUULLUULUUU row2_UULUUULLUULUUL

end HeunSpectralTrees.Finite.High.Generated
