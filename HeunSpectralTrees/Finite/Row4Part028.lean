module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULUUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨78125000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4d0c62682e3635a635071b8d318816c616a350b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,78125000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 9) (bits := 0x18c4d0c62682e27173038ca6b150630b18c2d31a816c7303639190)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULUU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUUULUUU row4_UULUUULLUUUULUUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨78125000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c2c614d46a1630b0350a6c616313188b0)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,78125000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1cc0e602c5630a63106a31858116c6a36318990)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨750000000,875000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 1 row4_UULUUULLUUUULULU row4_UULUUULLUUUULULL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULU : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨750000000,1000000000⟩⟩ := by
  exact Verified.join 2 row4_UULUUULLUUUULUU row4_UULUUULLUUUULUL

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUULL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,750000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x1ae716c6170b8532c6163590d71388b630870b1898c45bac14)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row4_UULUUULLUUUUL : Verified 4 ⟨⟨1029296875,1062500000⟩,⟨62500000,93750000⟩,⟨750000000,1000000000⟩,⟨500000000,1000000000⟩⟩ := by
  exact Verified.join 3 row4_UULUUULLUUUULU row4_UULUUULLUUUULL

end HeunSpectralTrees.Finite.High.Generated
