module

public import HeunSpectralTrees.Finite.BoxPlan

@[expose] public section

namespace HeunSpectralTrees.Finite.High.Generated

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c632c6363190e2636313197131b898c84c616308630b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUUUL : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c4c632c6263110c6163086c627131963131888630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUUU : Verified 0 ⟨⟨1162500000,1200000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUUUUUU row0_UUULUULULUUUUUL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUULU : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨937500000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18c6c632c6363190c626363131963131b1898c84c616308630b18426)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUULL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,937500000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  apply Verified.packed (fuel := 8) (bits := 0x18ec72e263190c6163086e2636313197131b898c8630b18434)
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUUL : Verified 0 ⟨⟨1125000000,1162500000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 1 row0_UUULUULULUUUULU row0_UUULUULULUUUULL

set_option maxHeartbeats 20000000 in
theorem row0_UUULUULULUUUU : Verified 0 ⟨⟨1125000000,1200000000⟩,⟨875000000,1000000000⟩,⟨750000000,1000000000⟩,⟨62500000,125000000⟩⟩ := by
  exact Verified.join 0 row0_UUULUULULUUUUU row0_UUULUULULUUUUL

end HeunSpectralTrees.Finite.High.Generated
